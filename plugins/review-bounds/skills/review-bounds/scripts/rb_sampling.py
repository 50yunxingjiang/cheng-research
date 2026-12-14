"""Worst-case hit and recognition guarantees under a fixed priority prefix."""
from math import comb
from fractions import Fraction as F
from secrets import SystemRandom
from rb_common import require, probability, ratio, rows, write_new, fingerprint

def hit(n,k,m,t):
    if n-k<m:return F(1)
    return 1-F(comb(n-k,m),comb(n-t,m))
def law(M,k,m):
    # X is the number of tail faults selected in a uniform k-subset.
    a=max(0,k-M+m);b=min(k,m)
    cnt=comb(m,a)*comb(M-m,k-a);total=comb(M,k)
    for x in range(a,b+1):
        yield x,F(cnt,total)
        if x<b:cnt=cnt*(m-x)*(k-x)//((x+1)*(M-m-k+x+1))
def rates(n,k,m,t,r):
    p=hit(n,k,m,t)
    if r is None:return {'hit':p}
    require(0<=r<=1,'Invalid recognition rate.')
    if r==1:return dict(hit=p,conditional=p,independent=p,marginal=p)
    if r==0:return dict(hit=p,conditional=F(0),independent=F(0),marginal=F(0))
    M=n-t;size=k-t
    if m>M:
        return dict(hit=p,conditional=r,independent=1-(1-r)**(m+k-n),marginal=r)
    target=r*F(size*m,M);carry=F(0);miss=F(0);power=F(1);last=0
    masses=list(law(M,size,m))
    for x,pr in masses:
        power*=(1-r)**(x-last);last=x
        miss+=power*pr
    for x,pr in reversed(masses):
        if target<=0:break
        if x<=0:raise ArithmeticError('Empty hit support')
        part=min(pr,target/x)
        carry+=part;target-=part*x
    return dict(hit=p,conditional=r*p,independent=1-miss,marginal=carry)
def max_prefix(n,k,m,target,criterion='hit',rho=None):
    if criterion=='marginal' and rho!=1:
        # The marginal lower bound can increase when a prefix is added.
        require((k+1)*(min(k,m)+1)<=180000 and n<=10000 and min(m,k)<=128,
                'Marginal design search too large. Check a specified --priority instead.')
        for j in range(k,-1,-1):
            if rates(n,k,m,j,rho)[criterion]>=target:return j
        return None
    def passes(t):
        if criterion=='hit' or rho==1:return hit(n,k,m,t)>=target
        if criterion=='conditional':return rho*hit(n,k,m,t)>=target
        return rates(n,k,m,t,rho)[criterion]>=target
    if not passes(0):return None
    a=0;b=k+1
    while a+1<b:
        j=(a+b)//2
        if passes(j):a=j
        else:b=j
    return a
def min_uniform(n,m,target):
    a=-1;b=n
    while a+1<b:
        j=(a+b)//2
        if hit(n,j,m,0)>=target:b=j
        else:a=j
    return b
def plan(args):
    n,k,m,t=args.n,args.budget,args.faults,args.priority
    require(1<=n<=200000 and 0<=k<=n and 1<=m<=n,'Require 1 <= faults <= n <= 200000 and 0 <= budget <= n.')
    require(t is None or 0<=t<=k,'Priority count is outside the review budget.')
    target=probability(args.target)
    require(target>0,'Target must be positive.')
    rho=probability(args.sensitivity) if args.sensitivity is not None else None
    crit=args.criterion
    require(crit=='hit' or rho is not None,'Recognition criteria require --sensitivity.')
    if rho not in (None,0,1):
        require(min(m,k)<=512 and min(m,k)*rho.denominator.bit_length()<=6000,
                'Exact sensitivity calculation too large. Use a simpler rate or request hit coverage only.')
    limit=max_prefix(n,k,m,target,crit,rho) if t is None else None
    feasible=limit is not None
    count=t if t is not None else (limit if feasible else 0)
    values=rates(n,k,m,count,rho)
    ok=values[crit]>=target
    answer={'task':'plan','population':n,'review_budget':k,'at_least_faults':m,'criterion':crit,
            'target':ratio(target),'target_met':ok,'recognition_floor':ratio(rho) if rho is not None else None,
            'specified_priority':t,'optimized':t is None,'evaluated_priority':count,
            'evaluated_random':k-count,'bounds':{s:ratio(r)for s,r in values.items()},
            'uniform_minimum_for_hit_only':min_uniform(n,m,target),
            'scope':'Fixed list and sample size, uniform without replacement outside a fixed priority prefix. Hit is inclusion, not guaranteed recognition.'}
    if t is None:
        answer['max_priority']=limit
        if not ok:answer['status']='no_feasible_prefix_in_this_design'
        if ok and count<k:answer['one_more_at_criterion']=ratio(rates(n,k,m,count+1,rho)[crit])
    if args.ids:
        require(bool(args.out),'Provide a fresh --out .json file to save a draw.')
        require(ok,'No draw. The selected assumptions do not meet the target.')
        records,digest=rows(args.ids,['id'])
        ids=[x['id'] for x in records]
        require(len(ids)==n,'Population size does not match the supplied IDs.')
        chosen=SystemRandom().sample(ids[count:],k-count)
        record={**answer,'task':'priority_draw','ids_sha256':digest,'priority_ids':ids[:count],'random_ids':chosen,
                'sampling':'system_random_without_replacement'}
        record['record_sha256']=fingerprint(record)
        write_new(args.out,record)
        answer.update(saved=True,record_sha256=record['record_sha256'],unique_ids=k)
    else:require(not args.out,'Saving a priority draw requires --ids.')
    return answer
