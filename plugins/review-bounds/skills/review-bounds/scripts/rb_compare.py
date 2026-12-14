"""Conditional score bounds for two fixed prediction sets under equal binary scoring."""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from rb_common import require,rows,strict_json,write_new

@dataclass(frozen=True)
class Item:
    key:str
    same:bool
    lower:int
    upper:int
    initial:int
    state:str
    def damage(self,side):
        return 0 if self.same else 1+(self.lower if side>0 else -self.upper)

def parse_rows(filename,allow_empty=False):
    dataset,digest=rows(filename,['id','left','right'],['mode','reference','refs'])
    out=[]
    for i,x in enumerate(dataset,1):
        a=x['left'];b=x['right'];code=x['id'];mode=x.get('mode','unknown')
        def check(truth,reason):require(truth,'Record '+str(i)+'. '+reason)
        check(mode in ('unknown','add','fixed','abstain'),'Use unknown, add, fixed or abstain for mode.')
        check(isinstance(a,str) and isinstance(b,str),'Predictions must be strings.')
        check(a==a.strip() and b==b.strip(),'Pre-normalize predictions and remove boundary whitespace.')
        check(allow_empty or (a and b),'Empty predictions require explicit --empty-is-abstain.')
        check(not ('refs' in x and 'reference' in x),'Use either refs or reference, never both.')
        if mode in ('unknown','abstain'):
            check('refs' not in x or x['refs'] in ('',[]),'Do not supply references for this mode.')
            check('reference' not in x or x['reference']=='','Do not supply references for this mode.')
            ref={''} if mode=='abstain' else set()
        else:
            if 'reference' in x:labels=[x['reference']]
            else:
                raw=x.get('refs')
                labels=strict_json(raw) if isinstance(raw,str) else raw
            check(isinstance(labels,list) and labels and all(isinstance(w,str) and w and w.strip()==w for w in labels),
                  'Provide a nonempty exact reference or an array of nonempty normalized strings.')
            ref=set(labels)
        val=int(a in ref)-int(b in ref)
        if a==b:lo=hi=0
        elif mode=='unknown':lo,hi=-1,1
        else:
            lo=val-int(mode=='add' and bool(b) and b not in ref)
            hi=val+int(mode=='add' and bool(a) and a not in ref)
        out.append(Item(code,a==b,lo,hi,val,mode))
    return out,digest

def checks(filename,index):
    if not filename:return {}
    data,_=rows(filename,['id','delta'])
    verified={}
    for i,x in enumerate(data,1):
        key=x['id'];v=x['delta']
        require(key in index,'Unrecognized review ID on review row '+str(i)+'.')
        require((type(v)==int and v in (-1,0,1))or (isinstance(v,str)and v in ('-1','0','1','+1')),
                'Review requires final left minus right credit of -1, 0 or 1.')
        require(not index[key].same or int(v)==0,'An identical pair cannot receive different scores on this rubric.')
        verified[key]=int(v)
    return verified

def top(distribution,budget):
    twos=min(budget,distribution[2])
    return 2*twos+min(distribution[1],budget-twos)
def limits(left,right,q):
    return dict(interval=[left,right],exact_margin=left if left==right else None,
        winner='left' if left>0 else 'right' if right<0 else 'tie' if left==right==0 else 'unresolved',
        claim_minimum=q,claim='yes' if left>=q else 'no' if right<q else 'unresolved')
def order(pending,verified_total,budget,lead,direction):
    # Plan an economical nominal certificate. Every actual decision still uses the full interval.
    if not pending:return [],None
    threshold=lead if direction==1 else 1-lead
    options=[]
    for c in [2,1,0]:
        value=direction*verified_total-budget*c
        buckets=[[],[],[]]
        for item in pending:
            lo=item.lower if direction==1 else -item.upper
            floor=lo-max(0,item.damage(direction)-c)
            value+=floor
            gain=direction*item.initial-floor
            buckets[gain].append(item)
        weights=[len(b)for b in buckets]
        need=max(0,threshold-value)
        if value+2*weights[2]+weights[1]<threshold:continue
        cost=(need+1)//2 if 2*weights[2]>=need else need-weights[2]
        options.append((cost,-c,buckets))
    if not options:return pending,None
    _,_,groups=min(options,key=lambda x:(x[0],x[1]))
    return [v for b in reversed(groups) for fixed in (False,True)for v in b if (v.lower==v.upper)==fixed],direction
def compare_core(items,verified,exceptions=None,lead=None,next_count=5):
    n=len(items)
    require(1<=next_count<=200000,'Queue count must be between 1 and 200000.')
    evidence=any(v.state!='unknown' and not v.same and v.key not in verified for v in items)
    require(exceptions is not None or not evidence,
            'Initial reference assumptions need an explicit --exceptions bound, or use unknown rows.')
    cap=0 if exceptions is None else exceptions
    require(0<=cap<=n,'Exception bound outside the item count.')
    require(lead is None or 1<=lead<=n,'Minimum lead must be an integer from 1 to the item count.')
    q=lead if lead is not None else 1
    spent=sum(int(v.key in verified and not v.lower<=verified[v.key]<=v.upper)for v in items)
    require(spent<=cap,'Verified differences exceed the stated exception budget. Recheck assumptions.')
    remain=cap-spent
    pending=[v for v in items if v.key not in verified and not v.same]
    fixed=sum(verified.values())
    lo=fixed+sum(v.lower for v in pending)-top(Counter(t.damage(1) for t in pending),remain)
    hi=fixed+sum(v.upper for v in pending)+top(Counter(t.damage(-1) for t in pending),remain)
    status=limits(lo,hi,q)
    outcome=status['winner'] if lead is None else status['claim']
    unsettled=[v for v in pending if v.lower<v.upper or remain>0]
    point=fixed+sum(v.initial for v in pending)
    confirmed=fixed+sum(v.initial for v in pending if v.lower==v.upper and not remain)
    direction=1 if point>=q else -1
    if outcome!='unresolved':queue=[];priority='none'
    elif any(v.state=='unknown'for v in unsettled) or (not point and lead is None):
        queue=sorted(unsettled,key=lambda v:-(v.upper-v.lower));priority='width_then_file'
    else:
        queue,_=order(unsettled,confirmed,remain,q,direction)
        priority='nominal_lower' if direction==1 else 'nominal_upper'
    return {'task':'compare','items':n,'explicitly_checked':len(verified),
        'identical':sum(v.same for v in items),'exceptions_allowed':cap,'exceptions_observed':spent,
        'exceptions_remaining':remain,'rows_still_variable':len(unsettled),
        'objective':'winner' if lead is None else 'left_minimum_lead','decision':outcome,
        'priority':priority,'next_ids':[v.key for v in queue[:next_count]],
        'can_stop_for_objective':outcome!='unresolved',**status,
        'scope':'Exact under the declared row ranges, exception budget, equal weights, stable predictions, same scoring and reliable checked margins. Queue order is a heuristic.'}
def compare(args):
    items,digest=parse_rows(args.input,args.empty_is_abstain)
    checked=checks(args.checks,{v.key:v for v in items})
    obj=compare_core(items,checked,args.exceptions,args.min_lead,args.limit)
    obj['source_sha256']=digest
    if args.out:write_new(args.out,obj)
    return obj
