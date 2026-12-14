"""Exact stopping bounds for fixed predictions and add-only exact-match references."""
from dataclasses import dataclass
from fractions import Fraction
from collections import Counter
from math import comb,ceil
from functools import lru_cache
from itertools import product,permutations

@dataclass(frozen=True)
class View:
    key:str
    margin:int
    lo:int
    hi:int
    def __post_init__(self):
        if not (-1<=self.lo<=self.margin<=self.hi<=1):raise ValueError(self.key)
    @property
    def w(self):return self.hi-self.lo

def view(key,a,b,valid,can_add):
    if not valid or ('' in valid and valid!={''}) or (can_add and '' in valid):
        raise ValueError('Initial references and abstentions must be explicit')
    m=int(a in valid)-int(b in valid)
    live=can_add and a!=b
    return View(key,m,m-int(live and bool(b) and b not in valid),m+int(live and bool(a) and a not in valid))

def sum_bounds(records):
    return [sum(getattr(v,k) for v in records) for k in ('lo','margin','hi')]

def sign(x):return int(x>0)-int(x<0)
def decide(lo,hi):
    if lo>hi:raise ValueError('empty interval')
    if lo>0:return 1
    if hi<0:return -1
    if lo==hi==0:return 0
    return None

STRATEGIES=('original','width','challenger','hybrid')
def make_order(views,model):
    if model not in STRATEGIES:raise ValueError('strategy')
    s=sign(sum(t.margin for t in views))
    rows=[v for v in views if v.w]
    def key(x):
        active=(s>0 and x.lo<x.margin) or (s<0 and x.hi>x.margin)
        if model=='original':return 0
        if model=='width' or s==0:return -x.w
        if model=='challenger':return -int(active)
        return (-int(active),-x.w)
    return sorted(rows,key=key)

def stop(views,open_one,strategy):
    if len({x.key for x in views})!=len(views):raise ValueError('duplicate ID')
    lo,est,hi=sum_bounds(views)
    trajectory=[(lo,est,hi)]
    for v in make_order(views,strategy):
        if decide(lo,hi) is not None:break
        z=open_one(v.key)
        if type(z)!=int or not v.lo<=z<=v.hi:raise ValueError('invalid completion for '+v.key)
        lo+=z-v.lo;hi+=z-v.hi;est+=z-v.margin
        trajectory.append((lo,est,hi))
    outcome=decide(lo,hi)
    if outcome is None:raise AssertionError('unresolved after every informative row')
    return len(trajectory)-1,outcome,trajectory

def _positive_k(c1,c2,threshold):
    # Fraction over the C(c1+c2,c2) equi-probable positive strings.
    p=c1+c2;den=comb(p,c2);acc=0
    for k in range(min(threshold,p)):
        m=min(c2,k,threshold-k-1);minimum=max(0,c2-p+k)
        if m<minimum:break
        if m==min(c2,k):
            acc+=den;continue
        j=minimum
        way=comb(k,j)*comb(p-k,c2-j)
        while True:
            acc+=way
            if j==m:break
            way=way*(k-j)*(c2-j)//((j+1)*(p-k-c2+j+1))
            j+=1
    return Fraction(acc,den)

@lru_cache(maxsize=2400)
def optimum(length,c1,c2,h):
    """Minimum, maximum, mean of hitting time on a uniform random permutation."""
    if not (0<=c1 and 0<=c2 and c1+c2<=length and h<=c1+2*c2):raise ValueError('infeasible')
    if h<=0:return 0,0,Fraction(0)
    best=(h+1)//2 if h<=2*c2 else h-c2
    worst=length-c1-c2+(h if h<=c1 else c1+(h-c1+1)//2)
    avg=Fraction(length+1,c1+c2+1)*_positive_k(c1,c2,h)
    assert best<=avg<=worst
    return best,worst,avg

def extrema(views,full):
    lo,m,hi=sum_bounds(views);s=sign(sum(full.values()))
    rows=[v for v in views if v.w]
    if s==0:
        return dict(n=len(rows),gains=None,threshold=None,best=len(rows),worst=len(rows),uniform=float(len(rows)),fraction=str(len(rows)))
    progress=[(full[v.key]-v.lo if s>0 else v.hi-full[v.key]) for v in rows]
    bound=(1-lo if s>0 else 1+hi);c=Counter(progress)
    assert sum(progress)>=bound
    best,worst,expect=optimum(len(rows),c[1],c[2],bound)
    return dict(n=len(rows),gains=[c[0],c[1],c[2]],threshold=bound,best=best,worst=worst,
                uniform=float(expect),fraction=str(expect))

def summarize(views,full):
    assert len(views)==len(full) and {q.key for q in views}==set(full)
    target=sum(full.values())
    lo,m,hi=sum_bounds(views)
    assert all(x.lo<=full[x.key]<=x.hi for x in views)
    z=extrema(views,full)
    obj={'initial':[lo,m,hi],'target':target,'changed':sign(target)!=sign(m),'widths':[sum(t.w==a for t in views) for a in (0,1,2)],**z}
    counts={};ends={};checked=0
    for model in STRATEGIES:
        revealed=set()
        def open_one(key):
            assert key not in revealed
            revealed.add(key)
            return full[key]
        n,s,seq=stop(views,open_one,model)
        assert s==sign(target) and n==len(revealed) and z['best']<=n<=z['worst']
        for i,(l,cur,h) in enumerate(seq):
            assert l<=target<=h and l<=cur<=h and ((decide(l,h) is None)==(i<n))
        counts[model]=n;ends[model]=seq[-1];checked+=len(seq)
    return {**obj,'queries':counts,'end':ends,'prefixes':checked}
