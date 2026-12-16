"""Finite checks for a lens-or-plane two-point memory."""
from itertools import product,combinations_with_replacement
from random import Random
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from two import TwoPoints as Pair
def sub(x,y):return [a-b for a,b in zip(x,y,strict=True)]
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def square(x):return dot(x,x)
def frame(points,scale):
    p=[F(t,scale)for t in points]
    d=len(p)+1
    den=1+square(p)
    return [[2*z/den for z in p]+[(2-den)/den]]+[
            [int(i==j)-2*p[i]*p[j]/den for j in range(d-1)]+[-2*p[i]/den]
            for i in range(d-1)]

def verify():
    rng=Random(161226430)
    events=Counter()
    digest=sha256()
    biggest=F(0)
    def check(p,row,trial,label):
        nonlocal biggest
        record=p.write(*row)
        assert p.write(*row[::-1])==record
        assert len(record)*8-p.bits in range(8)
        digest.update(len(record).to_bytes(4,"big")+record)
        for y,lost in trial:
            answer,info=p.read(record,y,True)
            err=square(sub(answer,lost))
            biggest=max(biggest,err/(p.goal**2))
            assert err<=p.goal**2,(row,p.gamma,p.rho,y,lost,answer,info)
            events[label]+=1
            events[info]+=1
    ball=[(F(i,2),F(j,2)) for i,j in product(range(-3,4),repeat=2) if i*i+j*j<=9]
    offsets=[(F(i,2),F(j,2)) for i,j in product(range(-2,3),repeat=2)if i*i+j*j<=4]
    for e in [F(1,2),F(1,16),F(1,2**22)]:
        p=Pair(2,4,0,1,e)
        for a,b in combinations_with_replacement(ball,2):
            check(p,(a,b),[(tuple(t+u for t,u in zip(point,v)),lost)for point,lost in [(a,b),(b,a)]
                             for v in offsets],"planar")
    def unit(d):
        base=frame([rng.randint(-7,7)for _ in range(d-1)],8)
        assert all(dot(x,y)==int(i==j) for i,x in enumerate(base) for j,y in enumerate(base))
        r=base[0]
        rng.shuffle(r)
        return tuple(r)
    def add(v,z,t):
        return tuple(a+t*b for a,b in zip(v,z))
    def noisy(x,eps):
        return add(x,unit(len(x)),eps*rng.choice([F(1),F(-1),F(0),F(1,3)]))
    for d in (2,3,4,7):
        for trial in range(300):
            eta,delta=rng.choice([(0,1),(1,0),(F(1,3),F(2,3)),(2,3)])
            gamma=eta+delta
            e=F(1,1<<rng.choice([1,4,8,16,35,81]))
            p=Pair(d,20*gamma,eta,delta,e*gamma)
            u=unit(d)
            c=add((F(0),)*d,unit(d),rng.choice([F(5),F(1,2),F(0)])*gamma)
            r=rng.choice([0,F(1),F(1)-e/16,F(1)-e/8,F(1)+e/16,F(1,2),F(2),F(7,2)])
            a,b=add(c,u,-r*gamma),add(c,u,r*gamma)
            check(p,[noisy(a,eta),noisy(b,eta)],[(noisy(a,delta),b),(noisy(b,delta),a)],"separate_errors")
            if d>1:
                # Split a legal total displacement of one between the two errors.
                # The opposite endpoint is pushed to its outward extremum.
                for sign in (-1,1):
                    old=add(c,u,sign*r*gamma)
                    target=add(c,u,-sign*(r*gamma+eta))
                    y=add(old,u,-sign*gamma)
                    check(p,[a,b],[(y,target)],"frontier")
    # Straddle the switch on both sides, including closed and non-dyadic cases.
    for d in (2,3,4,5,8):
        for acc in (F(1),F(3,4),F(1,10),F(1,1<<18),F(1,1<<200)):
            p=Pair(d,40,0,1,acc)
            for a in range(12):
                c=add((F(0),)*d,unit(d),F(17,2))
                direction=unit(d)
                for eps in (0,acc/128,-acc/128):
                    r=1+acc/2+eps
                    x=add(c,direction,r)
                    y=add(c,direction,-r)
                    obs=[(add(x,direction,-1),y),(add(y,direction,1),x)]
                    for _ in range(2):
                        obs.extend([(add(x,unit(d),1),y),(add(y,unit(d),1),x)])
                    check(p,[x,y],obs,"switch")
                    assert p.read(p.write(x,y),obs[0][0],True)[-1]==("plane" if eps>0 else "lens")
            # Test large aligned values and ties of the maximal component.
            for i in range(d):
                u=[F(0)]*d
                u[i]=1
                for z in (F(-15),F(-1,2),F(0),F(19,4)):
                    c=[F(0)]*d;c[(i+1)%d]=z
                    x=add(c,u,F(17,2));y=add(c,u,F(-17,2))
                    check(p,[x,y],[(add(x,u,1),y),(add(y,u,-1),x)],"axial")
    p=Pair(3,2,0,1,F(1,8))
    check(p,[(0,0,0),(1,0,0)],[((0,0,0),(1,0,0))],"ball_only")
    budgets=[]
    for d in (2,3,4,5):
        row=[]
        for t in (8,16,32,64,128,256):
            p=Pair(d,8,0,1,F(1,1<<t))
            row.append(dict(q=t,bits=p.bits,bytes=p.width,
                            direct_sum_bits=d*((8*d*(1<<t))-1).bit_length()))
        budgets.append(dict(dim=d,levels=row))
        assert abs((row[-1]['bits']-row[-2]['bits'])-128*(d+1)//2)<=2
    return dict(trials=dict(events),largest_squared_ratio=str(biggest),budgets=budgets,
                digest=digest.hexdigest())
if __name__=="__main__":
    if not __debug__: raise RuntimeError("assertions are required")
    import json
    print(json.dumps(verify(),indent=1,sort_keys=True))
