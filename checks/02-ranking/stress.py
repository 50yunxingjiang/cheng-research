"""Exploratory checks after the initial records had been scored."""
from conditional import Row,State,static_bound,certificate
from reproduce import file,evalrows
from confidence import band
from paired import decide
import random,statistics,math
from collections import Counter
from run import output

def nominal(rows,budget,tau):
    s=1 if sum(v.base for v in rows)>tau else -1
    q=tau+1 if s>0 else -tau
    oriented=[r.sign(s)for r in rows]
    options=[]
    for c in (2,1,0):
        def floor(v):return v.low-max(0,v.damage-c)
        base=sum(floor(v) for v in oriented)-c*budget
        def gain(v):return v.base-floor(v)
        order=sorted([z for z in oriented if not z.same],key=lambda v:(-gain(v),v.low==v.high))
        k=0
        while base<q:
            if k>=len(order):k=None;break
            base+=gain(order[k]);k+=1
        if k is not None:options.append((k,-c,[v.key for v in order]))
    result=min(options)
    assert result[0]==len(certificate(oriented,{t.key:t.base for t in oriented},budget,q)[0])
    return result
def comparisons(rows,final):
    results=[]
    D=sum(final.values())
    for tau in [0,118,237,356]:
        for cap in [0,1,12,119]:
            k,c,queries=nominal(rows,cap,tau)
            state=State(rows,cap)
            seen={}
            for key in queries:
                x,y=state.range()
                if x>tau or y<=tau:break
                seen[key]=final[key]
                state.reveal(key,final[key])
                x2,y2=state.range();assert x<=x2<=D<=y2<=y
            l,h=state.range()
            assert [l,h]==static_bound(rows,seen,cap)
            assert (l>tau)==(D>tau) and (h<=tau)==(D<=tau)
            results.append([tau,cap,k,-c,len(seen),l,h])
    return results
def gather():
    names,records=file('development')
    _,final,_,paired=evalrows(records,len(names),names.index('BERT'),names.index('nlnet'),2)
    reduced=[Row(v.key,0,-1,1,False)for v in paired if not v.same]
    return reduced,{r.key:final[r.key] for r in reduced},paired,final

def quantile(a,q):
    a=sorted(a);return a[math.ceil(len(a)*q)-1]
def run(seed=202612131357,repeats=4096):
    all_rows,full,_,_=gather();live=[r for r in all_rows if r.low!=r.high]
    N=len(live)
    D=sum(r.base for r in all_rows);final=sum(full.values())
    lo=sum(r.low for r in all_rows);hi=sum(r.high for r in all_rows)
    t=[(full[r.key]-r.base,full[r.key]-r.low,full[r.key]-r.high) for r in live]
    assert N>0 and all(-1<=x[0]<=1 for x in t)
    delta=Counter(v[0]for v in t)
    looks=[];x=8
    while x<N:
        looks.append(x);x*=2
    sizes=[50,100,200];traces={s:[]for s in sizes}
    observer=sorted(set(looks+sizes+[N]))
    rng=random.Random(seed)
    costs=[];wrong=0;fallback=0;not_covered=0;endmiss=0;conflict=0
    for rnd in range(repeats):
        seq=rng.sample(t,N)
        p=n=0;l=lo;h=hi
        previous=0;ll=lo;hh=hi;miss=False;done=False
        for m in observer:
            for d,a,b in seq[previous:m]:
                p+=int(d==1);n+=int(d==-1);l+=a;h+=b
            previous=m
            if m in sizes:
                a,b=band(N,m,p,n,400)
                left=max(l,D+a);right=min(h,D+b)
                result=decide(left,right) if left<=right else None
                traces[m].append((result,left<=final<=right,p-n,left,right))
            if m in looks:
                a,b=band(N,m,p,n,400*len(looks))
                ll=max(ll,l,D+a);hh=min(hh,h,D+b)
                miss=miss or not ll<=final<=hh
                if done:continue
                if ll>hh:
                    conflict+=1;continue
                s=decide(ll,hh)
                if s is not None:
                    costs.append(m);done=True
                    wrong+=int(s!=(int(final>0)-int(final<0)))
                    endmiss+=int(not ll<=final<=hh)
            elif m==N and not done:
                assert l==h==final
                costs.append(N);fallback+=1
        not_covered+=int(miss)
    fixed={}
    for m,table in traces.items():
        mid=[D+N*x[2]/m for x in table]
        fixed[m]=dict(decided=sum(a is not None for a,*_ in table),
                 no_call=sum(x[0] is None for x in table),wrong=sum(x[0] is not None and x[0]!=1 for x in table),
                 missed=sum(not x[1]for x in table),avg=statistics.mean(mid),
                 avg_width=statistics.mean(x[4]-x[3]for x in table),
                 sd=statistics.stdev(mid),lower=quantile(mid,.025),upper=quantile(mid,.975))
    return dict(repeats=repeats,seed=seed,alpha=.01,N=N,origin=D,final=final,delta=dict(delta),looks=looks,
        fixed=fixed,simultaneous=dict(mean=statistics.mean(costs),median=statistics.median(costs),
        q90=quantile(costs,.9),q95=quantile(costs,.95),failed=wrong,conflict=conflict,
        missedAtStop=endmiss,anyMiss=not_covered,distribution=dict(Counter(costs)),full=fallback))

if __name__=='__main__':
    _,_,x,y=gather()
    result={'adjusted':comparisons(x,y),'sampling':run()}
    print(result)
    output('stress.json',result)
