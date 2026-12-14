"""Offline reproduction of paired costs, sensitivities, empirical comparisons and sampling.
Requires CPython 3.10+ and only the standard library. Run without -O.
"""
from fractions import Fraction
from itertools import combinations
import json,gzip,sys
from pathlib import Path
import conditional,confidence
from conditional import Row,State,static_bound,certificate
from paired import View,summarize,decide,sign
from run import summary
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
def read(s):
    return json.loads((ROOT/(s+'.json')).read_bytes())
def enc(v):
    return json.dumps(v,sort_keys=True,separators=(',',':'))
def file(name):
    v=json.loads(gzip.decompress((ROOT/'derived'/(name+'.json.gz')).read_bytes()))
    return v['systems'],v['records']
def init(z,j,t):
    return (z[t]>>j)&1
def evalrows(records,n,i,j,t):
    v=[];d={};f1={};robust=[]
    for k,z in enumerate(records):
        a,b=z[6+i],z[6+j];live=z[1] and a!=b
        before=init(z,i,t)-init(z,j,t)
        d[k]=init(z,i,4)-init(z,j,4)
        addL=int(live and a and not init(z,i,t))
        addR=int(live and b and not init(z,j,t))
        row=View(k,before,before-addR,before+addL)
        v.append(row)
        robust.append(Row(k,row.margin,row.lo,row.hi,a==b))
        if row.w and t==2:f1[k]=(Fraction(z[6+n+i]),Fraction(z[6+n+j]))
    return v,d,f1,robust
def similarity(v,final,token):
    lo=sum(x.lo for x in v);hi=sum(x.hi for x in v);side=sign(sum(x.margin for x in v))
    def rank(x):
        a,b=token[x.key]
        l=x.margin-x.lo; r=x.hi-x.margin
        if side<0:l,r,a,b=r,l,b,a
        return l+r*a-l*b if side else x.w
    seen=0
    for x in sorted((x for x in v if x.w),key=rank,reverse=True):
        if decide(lo,hi) is not None:break
        lo+=final[x.key]-x.lo;hi+=final[x.key]-x.hi;seen+=1
    assert decide(lo,hi)==sign(sum(final.values()))
    return {'cost':seen,'last':[lo,hi],'score':sum(final.values())}
def test_squad():
    data=read('verification')
    labels,records=file('development')
    assert len(records)==data['questions'] and sum(z[1]for z in records)==data['open']
    for t,b in [(2,'first'),(3,'last')]:
        old=data[b]
        for i,m in enumerate(labels):
            for key,col in [('initial',t),('complete',4),('mislabeled',5)]:
                assert sum(init(z,i,col)for z in records)==old['scores'][m][key]
        recalc={};allparts={}
        for i,j in combinations(range(len(labels)),2):
            k=labels[i]+'--'+labels[j]
            x,d,f,r=evalrows(records,len(labels),i,j,t)
            recalc[k]=summarize(x,d);assert enc(recalc[k])==enc(old['pairs'][k])
            for a in sorted(set(z[0]for z in records)):
                xx=[q for q in x if records[q.key][0]==a]
                sk=str(a)+':'+k
                allparts[sk]=summarize(xx,{v.key:d[v.key]for v in xx})
                assert enc(allparts[sk])==enc(old['small'][sk])
            if k=='BERT--nlnet' and t==2:
                assert similarity(x,d,f)==read('overlap')['focal']
                # The fixed-rank sensitivity test returns row ordinal. Group identifiers are zero-based.
                assert conditional.edge(r,d)==read('sensitivity')['fixed_prefix']
                for p in read('sensitivity')['examined']:
                    assert conditional.run_case(r,d,p['errors'],p['tau'])==p
                order=sorted((u for u in r if not u.same),key=lambda y:(y.low==y.base,y.low==y.high))
                for tau,errors,count,low,high in read('matched'):
                    state=State(r,errors)
                    for u in order[:count]:
                        a,h=state.range();assert a<=tau<h
                        state.reveal(u.key,d[u.key])
                    assert state.range()==[low,high] and not low<=tau<high
                    assert static_bound(r,{u.key:d[u.key]for u in order[:count]},errors)==[low,high]
                confidence.gather=lambda:(r,d)
                assert confidence.selftest()==12090
                timing=confidence.run()
                assert json.loads(json.dumps(timing))==read('confidence')
        assert summary(recalc)==old['whole'] and summary(allparts)==old['article']
        print('SQuAD2',b,old['whole']['steps'],flush=True)
def test_transfer():
    data=read('transfer')
    for name,block in data['groups'].items():
        names,records=file(name)
        assert len(records)==block['total'] and len(names)==8
        for i,m in enumerate(names):
            assert block['systems'][m]==dict(initial=sum(init(z,i,2)for z in records),full=sum(init(z,i,4)for z in records))
        check={};sim=read('overlap')['groups'][name]['details']
        for i,j in combinations(range(len(names)),2):
            k=names[i]+'/'+names[j]
            v,d,f,r=evalrows(records,len(names),i,j,2)
            s=summarize(v,d);check[k]=s
            assert enc(s)==enc(block['details'][k]),(name,k)
            assert similarity(v,d,f)==sim[k]
        assert summary(check)==block['totals']
        print(name,len(check),summary(check)['steps'],flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Rerun without -O')
    test_squad();test_transfer();print('Verified all displayed costs and randomization checks.')
