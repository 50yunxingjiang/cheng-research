"""Exact arithmetic for nonadaptive finite-population review designs. Python standard library."""
from fractions import Fraction as F
from math import comb
from itertools import combinations
from collections import Counter

def choose(n,k):return comb(n,k) if 0<=k<=n else 0
def check(n,k,m,t,r):
    if not all(type(q)==int for q in (n,k,m,t)) or not (1<=m<=n and 0<=t<=k<=n and 0<=r<=1):raise ValueError('range')
def xlaw(M,k,m):
    den=comb(M,k)
    lo=max(0,k+m-M);hi=min(k,m)
    mass=comb(m,lo)*comb(M-m,k-lo)
    for i in range(lo,hi+1):
        yield i,F(mass,den)
        if i<hi:
            mass=mass*(m-i)*(k-i)//((i+1)*(M-m-k+i+1))
def worst(n,k,m,t,r=F(1)):
    """Sharp disclosure rates. Worst case has as few errors in the prefix as possible."""
    r=F(r);check(n,k,m,t,r)
    tail=n-t;mandatory=max(0,m-tail)
    law=[(i+mandatory,p)for i,p in xlaw(tail,k-t,m-mandatory)]
    hit=sum((p for i,p in law if i>0),F(0))
    independent=1-sum((p*(1-r)**i for i,p in law),F(0))
    conditional=r*hit
    if mandatory:marginal=r
    else:
        remaining=r*sum(i*p for i,p in law)
        marginal=F(0)
        for i,p in reversed(law):
            if not remaining:break
            assert i>0
            weight=min(p,remaining/i)
            remaining-=i*weight;marginal+=weight
        assert remaining==0
    assert 0<=marginal<=conditional<=independent<=hit<=1
    return dict(hit=hit,independent=independent,conditional=conditional,marginal=marginal)
def miss(n,k,m,t):
    check(n,k,m,t,1)
    return F(comb(n-k,m),comb(n-t,m)) if n-k>=m else F(0)
def most_priority(n,k,m,goal):
    goal=F(goal)
    if not 0<=goal<=1:raise ValueError('probability')
    if 1-miss(n,k,m,0)<goal:return None
    lo,hi=0,k+1
    while hi>lo+1:
        mid=(lo+hi)//2
        if 1-miss(n,k,m,mid)>=goal:lo=mid
        else:hi=mid
    return lo
def segment(h,n,k,r,l):
    M=n-h
    front=r*(k-l)/h if h else F(1)
    back=2*r*l/M-F(l*(l-1),M*(M-1))if M>=2 else F(1)
    return front,back
def global_two(n,k,r,fast=True):
    """Optimal guarantee and an attaining two-stratum design when at least two items are faulty."""
    r=F(r);check(n,k,2,0,r)
    best=None
    for h in range(n):
        a=max(0,k-h);b=min(k,n-h)
        def point(l):
            return segment(h,n,k,r,l)
        if fast:
            left=a;right=b
            while left<right:
                mid=(left+right)//2
                if min(point(mid))>=min(point(mid+1)):right=mid
                else:left=mid+1
            start=max(a,left-1);finish=min(b,left+1)
        else:start,finish=a,b
        for l in range(start,finish+1):
            x,y=point(l)
            options=[(min(x,y),F(l))]
            if l<finish:
                xd,yd=point(l+1);dx=xd-x;dy=yd-y
                if dx!=dy:
                    alpha=(y-x)/(dx-dy)
                    if 0<=alpha<=1:options.append((x+alpha*dx,l+alpha))
            for z,mass in options:
                if best is None or z>best[0]:
                    best=(z,h,mass)
    assert best is not None
    p,h,L=best
    assert p>=worst(n,k,2,0,r)['marginal']
    return best

def mixture(n,k,h,L):
    tail=n-h;l=L.numerator//L.denominator
    for x,weight in [(l,1-(L-l)),(l+1,L-l)]:
        if not weight:continue
        row=weight/(comb(h,k-x)*comb(tail,x))
        for a in combinations(range(h),k-x):
            for b in combinations(range(h,n),x):
                yield a+b,row
def evaluate_plan(n,plan,r):
    r=F(r);first=[F(0)]*n;both=Counter();check_sum=F(0)
    for s,p in plan:
        check_sum+=p
        for i in s:first[i]+=p
        for key in combinations(s,2):both[key]+=p
    assert check_sum==1
    return min(max(r*first[i],r*first[j],r*(first[i]+first[j])-both[(i,j)]) for i,j in combinations(range(n),2))
def switch_probability(n,k,m,required):
    t=most_priority(n,k,m,required)
    if t is None or t==k:return t,F(0)
    gap=miss(n,k,m,t+1)-miss(n,k,m,t)
    return t,(1-F(required)-miss(n,k,m,t))/gap
