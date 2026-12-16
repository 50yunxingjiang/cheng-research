"""A 19-bit live state for six independent cube frames.
Directions: 0,1 are opposite, as are 2,3 and 4,5. Relations: 0 same,
1 opposite, 2 perpendicular. All functions use only the standard library.
"""
from itertools import product
from collections import Counter
from fractions import Fraction
from secrets import randbelow
import json
R=6
FULL=9**R-6**R
BOUND=FULL+2**R*6*27
def digits(v,b,n):
    w=[]
    for _ in range(n):v,d=divmod(v,b);w.append(d)
    if v:raise ValueError('range')
    return w[::-1]
def number(a,b):
    val=0
    for x in a:
        if not 0<=x<b:raise ValueError('range')
        val=b*val+x
    return val
def element(x):return digits(x,3,3)[::-1]
def value(a):return number([t%3 for t in a[::-1]],3)
def plus(a,b):return value([i+j for i,j in zip(element(a),element(b))])
def times(a,b):
    # T^3+2T+1 is irreducible over F_3. Reduce T^3 to T-1.
    u=element(a);v=element(b)
    c=[0]*5
    for i,x in enumerate(u):
        for j,y in enumerate(v):c[i+j]+=x*y
    for i in [4,3]:
        c[i-2]+=c[i];c[i-3]-=c[i]
    return value(c[:3])
def logbook(z):
    # Enumerate exactly those 9-ary strings that contain a nonsingleton.
    rank=0;marked=False
    for i,t in enumerate(z):
        n=R-1-i
        rank+=t*9**n
        if not marked:rank-=min(6,t)*6**n
        marked=marked or t>=6
    if not marked:raise ValueError('singleton')
    return rank
def unrank(v):
    if not 0<=v<FULL:raise ValueError('not in ordinary range')
    z=[];marked=False
    for i in range(R):
        n=R-1-i
        for t in range(9):
            mass=9**n-(6**n if not marked and t<6 else 0)
            if v<mass:
                z.append(t);marked=marked or t>=6;break
            v-=mass
    return z
def projection(axis,key):
    a,b=divmod(axis,27)
    return plus(a,times(key,b))
def mark(o,u):
    return tuple(f if r==0 else f^1 if r==1 else 6+f//2 for r,f in zip(o,u,strict=True))
def signs(v):return number((x%2 for x in v),2)
def direction_axes(v):return number((x//2 for x in v),3)
def encode(o,u,key=None):
    if len(o)!=R or len(u)!=R:raise ValueError('length')
    number(o,3);number(u,6)
    z=mark(o,u)
    if max(z)>=6:return logbook(z)
    if key is None:key=randbelow(6)
    if not 0<=key<6:raise ValueError('key')
    return FULL+27*(6*signs(z)+key)+projection(direction_axes(z),key)
def accept(code,v):
    if len(v)!=R or not 0<=code<BOUND:raise ValueError('length or state')
    number(v,6)
    if code<FULL:
        return all((x==y if x<6 else y//2!=x-6)for x,y in zip(unrank(code),v))
    q,test=divmod(code-FULL,27);sgn,key=divmod(q,6)
    return signs(v)==sgn and projection(direction_axes(v),key)==test
def replay(u,v):
    # Exact number of successes among all 729 relations and 6 keys.
    good=0
    for o in product(range(3),repeat=6):
        if 2 in o:good+=6*int(accept(encode(o,u),v))
        else:good+=sum(accept(encode(o,u,key),v)for key in range(6))
    return good
def verify():
    assert all((t**3+2*t+1)%3 for t in range(3))
    assert all({times(a,b)for b in range(27)}==set(range(27))for a in range(1,27))
    # Check all ordinary encodings. Each has one exact test of membership.
    for i in range(FULL):
        z=unrank(i)
        assert len(z)==6 and max(z)>=6 and logbook(z)==i
    A=[[projection(x,k) for k in range(6)]for x in range(729)]
    pairs=Counter(sum(a==b for a,b in zip(i,j))for i in A for j in A)
    assert pairs[6]==729 and sum(pairs.values())==729**2 and set(pairs)=={0,1,6}
    for axis,sgn in product(range(729),range(64)):
        z=[2*x+s for x,s in zip(digits(axis,3,6),digits(sgn,2,6))]
        for key in range(6):
            code=encode((0,)*6,z,key)
            assert accept(code,z)
    # Lift from axis pairs: in a replay row each sign pattern occurs exactly once
    # among the singleton-only candidates. All other cells are tested exactly.
    cases=[]
    for h in (0,1,2,3,4,5,10,97,141,423,728):
        for t in (0,2,9):
            u=[2*a for a in digits(h,3,6)]
            v=[2*a+1 for a in digits(t,3,6)]
            expected=6+(0 if h==t else sum(a==b for a,b in zip(A[h],A[t])))
            assert replay(u,v)==expected
            cases.append(expected)
    assert max(cases)==7
    return dict(states=BOUND,uncompressed=9**6,bits=(BOUND-1).bit_length(),
        always_exact=FULL,signature_hits={str(k):v for k,v in pairs.items()},
        singleton_roundtrips=6**6*6,full_row_checks=len(cases),
        worst_fixed_replay=str(Fraction(7,6*729)),true_accept=1)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without optimization')
    print(json.dumps(verify(),indent=1,sort_keys=True))
