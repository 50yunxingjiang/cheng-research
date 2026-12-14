"""Fixed-size and simultaneous finite-population alternatives.
All probability statements concern randomness of uniform sampling only.
"""
from functools import lru_cache
from math import comb
from itertools import combinations,product
from fractions import Fraction
from collections import Counter
import random,statistics,math
from conditional import gather
from paired import sum_bounds,decide
from run import output

@lru_cache(maxsize=None)
def denominator(n,m):
    return comb(n,m)
def upper_tail_numerator(N,K,m,x):
    """Number of m-subsets taking >=x marked elements from N when K are marked."""
    if x<=max(0,m-N+K):return denominator(N,m)
    if x>min(K,m):return 0
    # update counts using integer ratios
    value=comb(K,x)*comb(N-K,m-x)
    total=value
    for j in range(x,min(K,m)):
        value=value*(K-j)*(m-j)//((j+1)*(N-K-m+j+1))
        total+=value
    return total
@lru_cache(maxsize=100000)
def lower(N,m,x,inv):
    """Smallest K whose right tail exceeds 1/inv."""
    if not x:return 0
    left=x-1;right=N-m+x
    den=denominator(N,m)
    while right-left>1:
        k=(left+right)//2
        if inv*upper_tail_numerator(N,k,m,x)>den:right=k
        else:left=k
    return right
def band(N,m,p,n,inv):
    return lower(N,m,p,inv)+lower(N,m,m-n,inv)-N, N-lower(N,m,m-p,inv)-lower(N,m,n,inv)
def selftest():
    checks=0
    for N in range(1,19):
      for m in range(1,N+1):
       for K in range(N+1):
        practical=range(max(0,m-N+K),min(m,K)+1)
        for inv in (4,100,400,3200):
            missing=0
            for x in practical:
                d=lower(N,m,x,inv)
                if d>K:missing+=comb(K,x)*comb(N-K,m-x)
                assert d<=N-m+x
            assert missing*inv<=comb(N,m)
            checks+=1
    for N in range(1,10):
     for plus in range(N+1):
      for neg in range(N-plus+1):
       for m in range(1,N+1):
        for inv in (8,400):
         mass=err=0
         for p in range(min(plus,m)+1):
          for n in range(min(neg,m-p)+1):
           ways=comb(plus,p)*comb(neg,n)*comb(N-plus-neg,m-p-n)
           if not ways:continue
           lo,hi=band(N,m,p,n,inv);mass+=ways
           if not lo<=plus-neg<=hi:err+=ways
         assert mass==comb(N,m) and inv*err<=4*mass
         checks+=1
    return checks
def quantile(a,q):
    a=sorted(a);return a[math.ceil(len(a)*q)-1]
def run(seed=202612131357,repeats=4096):
    all_rows,full=gather();live=[r for r in all_rows if r.low!=r.high]
    N=len(live)
    D=sum(r.base for r in all_rows);final=sum(full.values())
    lo=sum(r.low for r in all_rows);hi=sum(r.high for r in all_rows)
    t=[(full[r.key]-r.base,full[r.key]-r.low,full[r.key]-r.high) for r in live]
    assert N==1326 and all(-1<=x[0]<=1 for x in t)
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
    print('exact small coverage',selftest(),flush=True)
    v=run();print(v);output('confidence.json',v)
