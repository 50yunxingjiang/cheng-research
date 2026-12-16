"""Check byte-only reconstruction against independent latent histories."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from random import Random
from collections import Counter
import hashlib
import json
from reader import Problem, Grid, pack, recover

def report():
    kinds, counts = Counter(), Counter()
    worst = F(0)
    digest = hashlib.sha256()
    def prepare(p,old,force=None):
        val,info = pack(p,old,True,force)
        assert len(val)*8-info["bits"] in range(8)
        kinds[info["route"]] += 1
        for f in ("windows","exact","large","omitted"):
            if info.get(f,0):
                counts[f] += 1
        if info.get("windows") and not info["slack"]:
            counts["boundary"] += 1
        if len(info.get("chains",[])) > 1:
            counts["several_chains"] += 1
        digest.update(len(val).to_bytes(4,"big")+val)
        return val
    def check(p,record,now,left,right,kind):
        nonlocal worst
        bounds = recover(p,record,now,True)
        assert len(bounds) == p.k
        assert list(left) == sorted(left) and list(right) == sorted(right)
        assert bounds == sorted(bounds)
        for (u,v),a,b in zip(bounds,left,right,strict=True):
            assert 0 <= u <= a <= b <= v <= p.B,(p,record,now,bounds,left,right)
            radius = max((u+v)/2-a,b-(u+v)/2)
            assert radius <= p.goal
            worst = max(worst,radius/p.goal)
        counts[kind] += 1

    # Independent extremal truths at all unselected positions. Every chosen
    # pair has intersecting true-value intervals, including boundary cases.
    for m,n,B,eta,delta,rho in [
            (3,1,7,0,1,"1/7"), (3,1,7,1,0,"1/3"),
            (3,2,8,0,1,"1/5"), (4,2,6,"1/2","1/2","1/10"),
            (4,2,7,0,0,"1/4"), (4,1,5,0,1,"1/2"),
            (4,3,5,0,0,"3/2"), (5,4,4,0,0,"1/3")]:
        p = Problem(m,m-n,B,eta,delta,rho)
        eps = p.old
        lattice = list(range(-int(eps),B+int(eps)+1))
        possible = {}
        for a in lattice:
            low,high = max(0,a-eps),min(B,a+eps)
            possible[a] = [b for b in range(-1,B+2)
                if max(low,b-p.new) <= min(high,b+p.new)]
        for old in combinations_with_replacement(lattice,m):
            record = prepare(p,old)
            for keep in combinations(range(m),n):
                deleted = [a for i,a in enumerate(old) if i not in keep]
                bottom = [max(0,a-eps) for a in deleted]
                top = [min(B,a+eps) for a in deleted]
                for now in product(*(possible[old[i]] for i in keep)):
                    check(p,record,now,bottom,top,"lattice_histories")
    rng = Random(12052107)
    for iteration in range(3500):
        m = rng.randint(2,15)
        n = rng.randint(1,m-1)
        eta = F(rng.choice([0,0,1,2,5]),rng.choice([1,3,10]))
        delta = F(rng.choice([0,1,2,4,9]),rng.choice([1,4,100]))
        B = rng.choice([F(1,3),10,100,10000,10**10,10**19])
        rho = F(rng.choice([1,1,2,5,100]),rng.choice([1,10,81,10**6,10**22]))
        p = Problem(m,m-n,B,eta,delta,rho)
        center = rng.randrange(1001)
        def truth():
            a = rng.choice([center,0,1000,rng.randrange(1001),rng.randrange(1001)])
            return F(a,1000)*B
        orig = [truth() for _ in range(m)]
        def err():
            return rng.choice([1,-1,0,F(rng.randrange(-100,101),100)])
        old = [v+err()*eta for v in orig]
        chosen = set(rng.sample(range(m),n))
        now = [orig[i]+delta*err() for i in chosen]
        targets = sorted(orig[i] for i in range(m) if i not in chosen)
        rng.shuffle(old)
        rng.shuffle(now)
        rec = prepare(p,old)
        check(p,rec,now,targets,targets,"rational_histories")
        if iteration < 200:
            assert rec == pack(p,old[::-1])
            assert recover(p,rec,now) == recover(p,rec,now[::-1])
            try:
                recover(p,rec+b"\x00",now)
            except ValueError:
                counts["trailing_rejected"] += 1
            else:
                raise AssertionError("trailing byte")
    # Pack precisely saturated chains and sliding windows. Work with actual
    # rational values so grid construction is exercised as well as reading.
    for n in (1,2,3,4,6):
        for L in (3,7,19,127,10**7):
            for cap in (0,1,L//2,L-1):
                for j in (2,3,7):
                    B = 2*j*n+F(2*cap,L)
                    m = (n+1)*j
                    p = Problem(m,m-n,B,0,1,F(1,L))
                    for trial in range(6):
                        r = [rng.randint(0,cap) for _ in range(j+1)]
                        values = []
                        for i in range(j):
                            seq = [r[i]]+[rng.randint(0,cap)for _ in range(n-1)]+[r[i+1]]
                            values.extend(2*(i*n+a)+F(2*v,L) for a,v in enumerate(seq))
                        rec = prepare(p,values)
                        keep = set(rng.sample(range(m),n))
                        now = [values[t]+rng.choice([1,0,-1]) for t in keep]
                        deleted = [v for i,v in enumerate(values) if i not in keep]
                        check(p,rec,now,deleted,deleted,"chain_histories")
            for size in (n+2,2*n+1,2*n+2,4*n+3):
                p = Problem(size,size-n,2*size-F(2,L),0,1,F(1,L))
                values = [2*t+F(2*rng.randrange(L),L) for t in range(size)]
                rec = prepare(p,values)
                for off in range(size-n+1):
                    now = [v+rng.choice([-1,0,1]) for v in values[off:off+n]]
                    deleted = values[:off]+values[off+n:]
                    check(p,rec,now,deleted,deleted,"sliding_histories")

    # Force each coarse reader with no selected chain. A scheme that only
    # tested the shortest writer could otherwise omit the directory branch.
    for _ in range(320):
        m = rng.randint(2,12)
        n = rng.randint(1,m-1)
        p = Problem(m,m-n,1<<rng.choice([17,30,44,69]),0,1,3)
        assert Grid(p).L == 1
        values = sorted(rng.randrange(int(p.B)+1) for _ in range(m))
        keep = set(rng.sample(range(m),n))
        now = [values[i]+rng.choice([1,-1,0]) for i in keep]
        deleted = [v for i,v in enumerate(values) if i not in keep]
        for force in range(3):
            rec = prepare(p,values,force)
            check(p,rec,now,deleted,deleted,"forced_histories")
    return dict(records=sum(kinds.values()),routes=dict(kinds),tests=dict(counts),
                histories=sum(v for k,v in counts.items() if k.endswith("histories")),
                digest=digest.hexdigest(),max_ratio=str(worst))

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    print(json.dumps(report(),sort_keys=True,indent=2))
