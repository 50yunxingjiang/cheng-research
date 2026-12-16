"""Rational, sorted/unordered and near-transition tests of the graph/cut code."""
from one_missing import OneLost,diff,norm2
from fractions import Fraction as F
from random import Random
from collections import Counter
from itertools import combinations_with_replacement,product
import hashlib,json

def main():
    rng=Random(51435)
    def direction(d):
        q=[F(rng.randrange(-9,10),10) for _ in range(d-1)]
        t=norm2(q)
        v=[2*a/(1+t) for a in q]+[(1-t)/(1+t)]
        rng.shuffle(v)
        assert norm2(v)==1
        return v
    def add(x,y,t=F(1)):
        return tuple(a+t*b for a,b in zip(x,y))
    def move(x,t):
        return add(x,direction(len(x)),t)
    cases=Counter();tested=Counter()
    worst=F(0)
    checksum=hashlib.sha256()
    def check(p,old,values,label):
        nonlocal worst
        data,mode=p.encode(old,True)
        checksum.update(hashlib.sha256(data).digest())
        assert p.encode(old[::-1])==data and len(data)==p.width
        cases[mode]+=1
        for answer,observations in values:
            obs=observations[::-1]
            output=p.read(data,obs)
            sq=norm2(diff(output,answer))
            assert sq<=p.goal**2,(old,answer,observations,mode,output)
            tested[label]+=1
            worst=max(worst,sq/p.goal**2)
    # Every one-step cardinal displacement at small lattice positions.
    offsets=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
    for n in (1,2,3):
        p=OneLost(2,n,20,0,1,'1/5')
        grid=[(2,0),(0,2),(-2,0),(0,-2),(0,0)]
        for old in combinations_with_replacement(grid,n+1):
            def trials():
                for j,v in enumerate(old):
                    for delta in product(offsets,repeat=n):
                        yield v, [add(x,y) for x,y in zip(old[:j]+old[j+1:],delta)]
            check(p,old,trials(),"lattice")
    # Pairs on the exact and adjacent sides of the cutting inequality.
    for d in (2,3,5):
        for n in (1,2,4,8):
            for t in (10,24,40,80):
                eps=F(1,2**t)
                p=OneLost(d,n,8*n+8,0,1,eps)
                for factor in (0,F(1,2*n),F(1,n),2):
                    u=direction(d)
                    c=direction(d)
                    step=F(2)+factor*eps
                    old=[add(c,u,(i-F(n,2))*step) for i in range(n+1)]
                    def trials():
                        for j,x in enumerate(old):
                            rest=old[:j]+old[j+1:]
                            yield x,[add(y,u,(-1 if j==0 else 1)) for y in rest]
                            yield x,[move(y,1) for y in rest]
                    check(p,old,trials(),"long")
    for t in range(420):
        n=rng.choice([1,2,3,4,5,11])
        d=rng.choice([2,3,5])
        h,w=rng.choice([(0,1),(1,0),(F(2,3),F(1,3)),(1,2)])
        p=OneLost(d,n,80,h,w,F(1,10**rng.randint(1,10)))
        truth=[move([F(0)]*d,rng.choice((0,1,2,3,6,11))) for _ in range(n+1)]
        old=[move(v,h)for v in truth]
        now=[move(v,w)for v in truth]
        check(p,old,[(v,now[:j]+now[j+1:])for j,v in enumerate(truth)],"jitter")
    check(OneLost(3,2,4,0,1,'1/8'),[(0,0,0)]*3,
          [((0,0,0),[(0,0,0),(0,0,0)])],"constant")
    assert all(cases[x]>0 for x in ["ball","single","lens","plane","components"])
    costs={}
    for d,n in [(2,2),(3,5),(4,3)]:
        row={}
        for q in [16,32,128,512,1024]:
            p=OneLost(d,n,8*n,0,1,F(1,1<<q))
            row[q]=(p.bits,{x:(v-1).bit_length() for x,v in p.options.items()})
        costs[f"d{d}_n{n}"]=row
        assert abs(row[1024][0]-row[512][0]-(d+1)*256)<=2
    return dict(routes=cases,histories=tested,max_squared_ratio=str(worst),budget=costs,sha256=checksum.hexdigest())

if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(main(),sort_keys=True,indent=1))
