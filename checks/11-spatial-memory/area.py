"""Finite certificates for separated samples, the area bound and scale weights."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb,log
from hashlib import sha256
import json

def samples(gap,layers):
    # At each scale record twice the path integral with a common denominator.
    # Coordinates have denominator (2b)^layers * 2 for gap = a/b.
    a,b=gap.numerator,gap.denominator
    unit=2*(2*b)**layers
    initial=unit//2
    pts=[(initial,initial,0)]
    for j in range(layers):
        diff=Q(unit,4)*(1+gap)*((1-gap)/2)**j
        assert diff.denominator==1
        v=int(diff)
        pts=[(x+i*v,y+k*v,z+i*v*(2*y+k*v))for x,y,z in pts
             for i,k in product([-1,1],repeat=2)]
    return pts,unit

def test(gap,layers):
    pts,U=samples(gap,layers)
    total=0
    low=U**2
    worst=(0,1)
    for (x,y,z),(u,v,w) in combinations(pts,2):
        sq=(x-u)**2+(y-v)**2
        area=abs(z-w-(x-u)*(y+v))
        assert sq>0 and area*gap.numerator**2<=2*sq*gap.denominator**2
        if area*worst[1]>worst[0]*sq:worst=(area,sq)
        low=min(sq,low)
        total+=1
    assert total==comb(4**layers,2)
    assert Q(low,U**2)>=(gap*((1-gap)/2)**(layers-1))**2
    return dict(gap=str(gap),layers=layers,samples=len(pts),pairs=total,
                distortion=str(Q(worst[0],2*worst[1])),bound=str(1/gap**2),
                dimension=log(4)/log(2/(1-float(gap))),
                checksum=sha256(json.dumps(pts).encode()).hexdigest())

def weights():
    worst=Q(0)
    for i in range(1,256):
        a=Q(i,257)
        seq=[a*Q(2)**j for j in range(-40,41)]
        s=sum(min(k,1/k)for k in seq)
        assert s<=4
        worst=max(worst,s)
    return dict(tests=255,maximum=float(worst),exact=str(worst))

def constants():
    # mean circulation of the comparison polygon and perturbation cost
    c=Q(1,16384)
    bad=Q(1,4)
    rows=Q(1,4)-c/bad
    assert rows>=Q(1,8)
    A=32*c*(1+Q(9,4))*4
    maximum=((Q(5,2)**2+1)+1)*A
    assert maximum<Q(1,4)
    return dict(allowed=str(Q(1,4)),upper=str(maximum),margin=str(Q(1,4)-maximum))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("requires assertions")
    print(json.dumps(dict(construction=[test(g,5) for g in (Q(1,3),Q(1,8),Q(1,32),Q(1,1000))],
                         scale=weights(),rectangle=constants()),indent=1,sort_keys=True))
