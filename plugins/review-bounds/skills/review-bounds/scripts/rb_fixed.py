"""Single-look sampling of normalized disagreements. Never accepts a convenience sample."""
from math import comb
from fractions import Fraction as F
from secrets import SystemRandom
from rb_common import require,ratio,probability,write_new,fingerprint,text_file,strict_json
from rb_compare import parse_rows,checks,limits

def tail_above(N,k,n,x,risk,den):
    # Exact strict comparison of P(HG(N,k,n) >= x) with a rational risk.
    if x<=max(0,n-N+k):return True
    if x>min(k,n):return False
    term=comb(k,x)*comb(N-k,n-x)
    total=term;cut=den*risk.numerator
    for j in range(x,min(k,n)):
        if total*risk.denominator>cut:return True
        term=term*(k-j)*(n-j)//((j+1)*(N-k-n+j+1))
        total+=term
    return total*risk.denominator>cut
def lower(N,n,x,risk):
    if x==0:return 0
    if n==N:return x
    l=x-1;r=N-n+x;den=comb(N,n)
    while r>l+1:
        m=(l+r)//2
        if tail_above(N,m,n,x,risk,den):r=m
        else:l=m
    return r
def range_at(N,n,pos,neg,alpha):
    require(0<n<=N and 0<=pos and 0<=neg and pos+neg<=n and 0<alpha<1,'Invalid sample counts or risk.')
    d=alpha/4
    raw=(lower(N,n,pos,d)+lower(N,n,n-neg,d)-N, N-lower(N,n,n-pos,d)-lower(N,n,neg,d))
    hard=(pos-neg-N+n,pos-neg+N-n)
    return [max(raw[0],hard[0]),min(raw[1],hard[1])],list(hard)

def validate_counts(N,n,risk,lead,size):
    require(type(n)==int and 1<=n<=N,'Sample size must be positive and no larger than the disagreement count.')
    require(min(n,N-n)<=3000,'Exact inversion requires at most 3000 sampled or 3000 unsampled disagreements.')
    require(0<risk<1,'Risk must be strictly between zero and one.')
    require(lead is None or (type(lead)==int and 1<=lead<=size),'Minimum lead outside the item count.')
def draw(args):
    records,digest=parse_rows(args.input,args.empty_is_abstain)
    ids=[v.key for v in records if not v.same]
    require(ids,'No disagreement to sample. Both predictions always match each other.')
    alpha=probability(args.risk)
    validate_counts(len(ids),args.size,alpha,args.min_lead,len(records))
    plan={'format':'review-bounds/single-look-v1','source_sha256':digest,
          'items':len(records),'disagreements':len(ids),'size':args.size,
          'empty_is_abstain':args.empty_is_abstain,'min_lead':args.min_lead,
          'risk':args.risk,'ids':SystemRandom().sample(ids,args.size)}
    plan['record_sha256']=fingerprint(plan)
    write_new(args.out,plan)
    return {'task':'draw','saved':True,'disagreements':len(ids),'to_check':args.size,
            'risk':ratio(alpha),'record_sha256':plan['record_sha256'],
            'scope':'Keep this first fixed sample unchanged. Review every selected ID once without peeking, replacing or stopping early.'}
def estimate(args):
    fmt,body,_=text_file(args.draw)
    require(fmt=='.json','Supply the original draw JSON.')
    plan=strict_json(body)
    fields={'format','source_sha256','items','disagreements','size','empty_is_abstain','min_lead','risk','ids','record_sha256'}
    require(isinstance(plan,dict) and plan.keys()==fields and plan['format']=='review-bounds/single-look-v1',
            'Expected a fixed-size draw created by this program.')
    seal=plan.pop('record_sha256')
    require(fingerprint(plan)==seal,'Draw content changed. Use the unchanged first draw.')
    require(type(plan['empty_is_abstain'])==bool and isinstance(plan['risk'],str),'Malformed draw.')
    items,digest=parse_rows(args.input,plan['empty_is_abstain'])
    index={v.key:v for v in items}
    eligible={v.key for v in items if not v.same}
    N=len(eligible);n=plan['size'];ids=plan['ids'];lead=plan['min_lead'];risk=probability(plan['risk'])
    validate_counts(N,n,risk,lead,len(items))
    require(plan['source_sha256']==digest and plan['items']==len(items) and plan['disagreements']==N,'Original population changed.')
    require(isinstance(ids,list) and all(isinstance(z,str) for z in ids) and len(set(ids))==len(ids)==n
            and set(ids)<=eligible,'Invalid sample membership.')
    labels=checks(args.checks,index)
    require(set(labels)==set(ids),'Review exactly the sampled IDs, with no substitutions or omissions.')
    p=sum(v==1 for v in labels.values());m=sum(v==-1 for v in labels.values())
    (lo,hi),hard=range_at(N,n,p,m,risk)
    require(lo<=hi,'Interval conflict. Check the sampling process and labels. No verdict.')
    q=lead if lead is not None else 1
    exact=limits(*hard,q);uncertain=limits(lo,hi,q)
    decision='winner' if lead is None else 'claim'
    # Do not present an inferential point interval as an exact tally.
    uncertain.pop('exact_margin')
    obj={'task':'estimate','population':len(items),'disagreements':N,'checked':n,'left_only':p,'right_only':m,
        'sample_ties':n-p-m,'fixed_size_estimate':float(F(N*(p-m),n)),
        'risk_upper_bound':ratio(risk),'confidence_at_least':ratio(1-risk),
        'statistical':uncertain,'deterministic':exact,
        'objective':'winner' if lead is None else 'left_minimum_lead',
        'decision':uncertain[decision],'deterministic_decision':exact[decision],
        'record_sha256':seal,
        'scope':'One fixed uniform sample of all disagreements. No redraw, picked stopping time, population change or cherry-picked checks. The confidence interval is not a proof.'}
    if args.out:write_new(args.out,obj)
    return obj
