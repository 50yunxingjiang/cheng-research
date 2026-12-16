"""Reference sizes at common accuracy and an independent lower-bound audit."""
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
import json
from two import TwoPoints,up_root,square,inner

def lower():
    # d=2 or 3. t=1/4, m=z e-t u, two endpoints m +/- u.
    # Use z-grid 1/64 and direction grids with pair separation >= 1/8.
    # Three targets at the same observation certify conflict.
    eps=Q(1,1<<16)
    out=[]
    for n in (2,3):
        axis=[Q(0)]*(n-1)+[Q(1)]
        cap=[]
        for p in product(range(-3,4),repeat=n-1):
            w=[Q(x,10) for x in p]
            d=1+square(w)
            u=tuple([2*x/d for x in w]+[(2-d)/d])
            assert square(u)==1 and u[-1]>=Q(1,2)
            cap.append(u)
        def sub(x,y):
            return tuple(a-b for a,b in zip(x,y))
        def plus(x,y):
            return tuple(a+b for a,b in zip(x,y))
        assert all(square(sub(x,y))>=1024*eps for x,y in combinations(cap,2))
        pair=TwoPoints(n,4,0,1,eps)
        items=[]
        for i,u in product(range(9),cap):
            z=Q(i,64)
            c=tuple(z*j-a/4 for a,j in zip(u,axis))
            record=pair.write(plus(c,u),sub(c,u))
            items.append((c,u,record))
        # If two opposite target points a,b mandate a small lens of radius
        # 1+eps, and target c is outside that lens's admissible-center
        # radius, their minimum enclosing radius must exceed 1+eps.
        # Check this directly with exact dot products for a triangle.
        def radius2(a,b,c):
            A,B,C=sorted((square(sub(a,b)),square(sub(b,c)),square(sub(a,c))))
            if A+B<=C:
                return C/4
            return A*B*C/(2*A*B+2*B*C+2*A*C-A*A-B*B-C*C)
        def test(a,b):
            c,u,_=a
            m,v,_=b
            p,q=plus(c,u),sub(c,u)
            for x,y in ((plus(m,v),sub(m,v)),(sub(m,v),plus(m,v))):
                if square(sub(x,c))<=1:
                    if radius2(p,q,y)>(1+eps)**2:
                        return True
            return False
        count=0
        for a,b in combinations(items,2):
            assert a[-1]!=b[-1] and (test(a,b) or test(b,a))
            count+=1
        out.append(dict(d=n,n=len(items),pairs=count))
    return out

def sizes():
    raw=json.loads((Path(__file__).parent/"verified.json").read_bytes())
    result=[]
    for g in raw['budgets']:
        d=g['dim']
        for item in g['levels']:
            q=item['q']
            x=TwoPoints(d,8,0,1,Q(1,1<<q))
            assert item['bits']==x.bits and item['bytes']==x.width
            # Equal-width Cartesian grid on [-8,8]^d. Covering error <= 2^-q.
            r=up_root(d*(8<<q)**2)
            direct=(r**d-1).bit_length()
            result.append(dict(d=d,q=q,record=x.bits,grid_sum=direct,
                lens=(x.together-1).bit_length(),plane=(x.separate-1).bit_length()))
    return result

if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(dict(sizes=sizes(),conflicts=lower()),sort_keys=True,indent=1))
