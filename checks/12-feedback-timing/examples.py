"""Finite rational examples of pre-setting one row too soon.
Rows are normalized selected directions. Each is a rotated normalized cube vertex.
"""
import json
from fractions import Fraction as Q

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def norm(x):return dot(x,x)
def plus(a,b,s=1):return tuple(x+s*y for x,y in zip(a,b,strict=True))
def mul(p,r):return tuple(a*r for a in p)
def example(d,m):
    t=Q(1,2**m)
    h=Q(6,5)*t/(1+t*t)
    delta=t*h
    ex=lambda i:tuple(Q(i==j)for j in range(d))
    e,g,hz,j=map(ex,range(4))
    if d==4:
        old=(e,g,(Q(12,13),Q(3,13),Q(4,13),Q(0)),j)
        p=plus(mul(g,Q(4,5)),mul(hz,Q(-3,5)))
        w=e;power=3;err=2
    elif d==5:
        old=(plus(mul(e,Q(3,5)),mul(hz,Q(4,5))),g,e,
             plus(mul(g,Q(3,5)),mul(j,Q(4,5))),ex(4))
        p=plus(mul(e,Q(4,5)),mul(hz,Q(-3,5)))
        w=g;power=4;err=0
    else:raise ValueError
    Y=tuple(dot(a,plus(p,w,h))**2 for a in old)
    assert Y==tuple(dot(a,plus(p,w,-h))**2 for a in old)
    assert all(norm(a)==1 for a in old)
    inc=[plus(plus(p,w,s*h),hz,delta)for s in (1,-1)]
    assert all(norm(a)==1 for a in inc)
    assert norm(plus(*inc,-1))==(2*h)**2<norm(plus(*inc))
    mismatch=max(abs(dot(a,x)**2-y) for x in inc for a,y in zip(old,Y))
    assert all(dot(a,x)**2==y for x in inc for u,(a,y) in enumerate(zip(old,Y))if u!=err)
    if d==4:assert mismatch==(96*h*delta+16*delta**2)/169
    else:assert mismatch==Q(16,25)*delta**2
    assert h**power/3<=mismatch<=h**power
    return dict(m=m,half_distance=str(h),public=list(map(str,Y)),plus=list(map(str,inc[0])),
                minus=list(map(str,inc[1])),error=str(mismatch),scaled_error=str(mismatch/h**power))
def main():
    return {d:[example(d,m)for m in [2,3,4,8,12,16,24,32,64]]for d in (4,5)}
if __name__=='__main__':print(json.dumps(main(),indent=1))
