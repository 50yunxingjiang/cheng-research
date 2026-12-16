"""Exact deletion / bounded movement tests, independent of fine quantization."""
from itertools import combinations_with_replacement, combinations, product
from random import Random
from collections import Counter
import json
from digits import Digits
import translation, slots

def test():
    checks = Counter()
    def take(kind,values,*args):
        w = Digits()
        if kind == "slot":
            turns = slots.encode(w,values,*args)
            checks["rounds_"+str(turns)] += 1
        elif kind == "origin":
            translation.write(w,values,*args)
        else:
            w.bag(values,args[0])
        return w.bytes()

    def verify(kind,values,data,*args):
        w = Digits(data)
        if kind == "slot":
            recovered = slots.decode(w,len(values),*args)
        elif kind == "origin":
            recovered = translation.read(w,len(values),*args)
        else:
            recovered = w.multiset(len(values),args[0])
        w.check()
        assert list(values) == recovered, (values,data.hex(),recovered,args)
        checks[kind] += 1

    for m,K,r in ((2,16,1),(3,10,1),(4,6,1),(4,7,0),(3,5,2)):
        for old in combinations_with_replacement(range(K),m):
            verify("sorted",old,take("sorted",old,K),K)
            data = take("origin",old,K,r)
            for y in slots.neighborhood(old,K,r):
                verify("origin",old,data,K,y,r)
            for n in range(1,m):
                data = take("slot",old,K,n,r)
                side = set()
                for chosen in combinations(old,n):
                    for terms in product(*(range(max(z-r,0),min(K,z+r+1)) for z in chosen)):
                        side.add(tuple(sorted(terms)))
                for now in sorted(side):
                    verify("slot",old,data,K,now,r)
    rng = Random(21122026)
    for count in range(800):
        m = rng.randrange(2,18)
        K = (1 << rng.choice([1,3,4,5,7,10,12,23,39,70,90])) + rng.randrange(m)
        r = rng.choice([0,1,2,4])
        n = rng.randrange(1,m)
        z = rng.randrange(K)
        old = sorted(rng.choice([z,z,min(K-1,z+1),rng.randrange(K),0,K-1]) for _ in range(m))
        now = [min(K-1,max(0,x+rng.randint(-r,r)))for x in rng.sample(old,n)]
        data = take("slot",old,K,n,r)
        verify("slot",old,data,K,now,r)
        if count < 100:
            verify("origin",old,take("origin",old,K,r),K,now[0],r)
        checks["random"] += 1
    return dict(checks)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(test(),indent=2,sort_keys=True))
