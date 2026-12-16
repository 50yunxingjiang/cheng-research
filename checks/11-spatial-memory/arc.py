"""One message for many four-point records at the limiting radius.

Everything here is finite. A rational polygonal approximation to a
small-angle Koch arc supplies positions and directions. Cross-pair checks
use no trigonometry, random choices or sampling of directions.
"""
from fractions import Fraction as F
from itertools import permutations,combinations
from math import log
import json

def vertices(q,steps):
    # Four directions 0, +theta, -theta, 0 with tan(theta/2)=1/q.
    axis=q*q+1
    parts=[(axis,0),(axis-2,2*q),(axis-2,-2*q),(axis,0)]
    out=[(1,0)]
    for _ in range(steps):
        out=[(x*u-y*v,x*v+y*u) for x,y in out for u,v in parts]
    N=(4*q*q)**steps
    x=t=z=0
    points=[(x,t,z)]
    for dx,dt in out:
        z+=dx*(2*t+dt)
        x+=dx
        t+=dt
        points.append((x,t,z))
    assert x==N and t==0
    return N,points

def cross(N,points):
    # All triples are over a common denominator. c=(x,z), axis = (-2t,1-t^2)/(1+t^2).
    R=N*128
    S=R*R
    out=[]
    for x,t,z in points:
        d=S+t*t
        a,b=-2*t*R,S-t*t
        assert a*a+b*b==d*d
        out.append((x*R,z,a,b,d))
    return S,out

def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def square(v):return sum(x*x for x in v)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,v):return tuple(a*x for x in v)
def feasible(record,report,sign):
    # +1 means the last point was deleted.
    known=record[:3] if sign>0 else record[1:]
    return any(all(square(sub(a,b))<=1 for a,b in zip(known,permuted))
               for permuted in permutations(report))

def solve(q=10,depth=5):
    N,arc=vertices(q,depth)
    S,pairs=cross(N,arc)
    ratio=(0,1);tested=0
    ex=(F(0),F(1))
    records=[]
    for x,z,a,b,d in pairs:
        c=(F(x,S),F(z,S))
        u=(F(a,d),F(b,d))
        # Each point is within 1/4 of its nominal rank on the vertical chain.
        assert square(c)<F(1,16)**2 and square(sub(u,ex))<F(1,16)**2
        records.append([add(c,mul(i,u)) for i in (-3,-1,1,3)])
    for i,(x,z,a,b,d) in enumerate(pairs):
        for y,w,g,h,f in pairs[i+1:]:
            # Cross distances for starts differing by one slot. The maximum
            # squared distance occurs at one of the two outer pairs.
            dx,dz=x-y,z-w
            D=d*f
            ux,uz=a*f-g*d,b*f-h*d
            dp=(dx*ux+dz*uz)
            angles=ux*ux+uz*uz
            e=(dx*dx+dz*dz)*D*D+4*abs(dp)*S*D+3*angles*S*S
            b2=2*abs(dx*(a*f+g*d)+dz*(b*f+h*d))*D*S
            assert e>b2,"two distinct records could have opposite endpoint losses"
            if b2*ratio[1]>e*ratio[0]:ratio=b2,e
            tested+=1
    assert tested==len(records)*(len(records)-1)//2
    assert len(set(tuple(t)for t in records))==len(records)
    # In each record, the three gap centers give one report compatible
    # with either end loss. Check the radius at both endpoints.
    for item in records:
        center=mul(F(1,2),add(item[0],item[-1]))
        report=[mul(F(1,2),add(u,v)) for u,v in zip(item,item[1:])]
        assert feasible(item,report,1) and feasible(item,report,-1)
        assert square(sub(item[0],center))==9 and square(sub(item[-1],center))==9
    # Verify the all-bijections reading rule explicitly on a smaller arc.
    # Any pair at different indices by >=2 is necessarily too far away.
    sampled=0
    for c1,c2 in combinations(records[::32],2):
        for first,last in [(c1,c2),(c2,c1)]:
            for order in permutations(last[1:]):
                assert max(square(sub(x,y))for x,y in zip(first[:3],order))>4
                sampled+=1
    return dict(inverse_tan_half=q,depth=depth,points=len(records),pairs=tested,
                max_ratio=float(F(*ratio)),exact_max=str(F(*ratio)),
                explicit_permutation_checks=sampled,
                dimension=log(4)/log(4*q*q/(q*q+1)))
if __name__=="__main__":
    if not __debug__:raise RuntimeError("all assertions are required")
    print(json.dumps(solve(),sort_keys=True,indent=1))
