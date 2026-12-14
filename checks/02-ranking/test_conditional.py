"""Exhaust all distinct row types up to a finite prefix and compare every feasible label completion."""
from conditional import *
import random
def unit(types):
    rows=[Row(str(i),*t)for i,t in enumerate(types)]
    n=len(rows)
    possible=list(product(*[([0] if t.same else [-1,0,1]) for t in rows]))
    masks=[tuple(i for i in range(n) if (j>>i)&1) for j in range(1<<n)]
    tested=0;sets=0
    for k in range(n+1):
        targets=[v for v in possible if sum(t.breach(z)for t,z in zip(rows,v))<=k]
        witness={}
        for mask in masks:
            pools={}
            for choice in targets:
                z=tuple(choice[i] for i in mask)
                pools.setdefault(z,[]).append(sum(choice))
            for z,b in pools.items():
                reviewed={str(i):r for i,r in zip(mask,z)}
                bound=static_bound(rows,reviewed,k)
                lo,hi=min(b),max(b)
                assert bound==[lo,hi] and dual_lower(rows,reviewed,k)==lo
                state=State(rows,k)
                for key,result in reversed(list(reviewed.items())):
                    before=state.range();state.reveal(key,result)
                    assert before[0]<=state.range()[0]<=state.range()[1]<=before[1]
                assert state.range()==bound
                witness[mask,z]=lo;sets+=1
        for y in targets:
            results={str(i):t for i,t in enumerate(y)}
            feasible=[(len(m),witness[m,tuple(y[i]for i in m)])for m in masks]
            for h in range(-n,n+2):
                exact=min((s for s,d in feasible if d>=h),default=None)
                est=certificate(rows,results,k,h)
                assert (None if est is None else len(est[0]))==exact,(types,k,y,h)
                tested+=1
    return tested,sets
if __name__=='__main__':
    from itertools import combinations_with_replacement as unordered
    from time import perf_counter
    start=perf_counter()
    states=[(0,0,0,True)]+[(l,l,h,False)for l in [-1,0,1]for h in range(l,2)]
    sets=cases=tables=0
    for n in range(4):
        for types in unordered(states,n):
            a,b=unit(types);sets+=b;cases+=a;tables+=1
    print('exact tables, bounds, certificates',tables,sets,cases,flush=True)
    prng=random.Random(1320987)
    n=0
    for _ in range(25):
        p=prng.randint(4,6);a,b=unit(prng.choices(states,k=p))
        n+=1;sets+=b;cases+=a
    print('including random',tables+n,sets,cases,'elapsed s',perf_counter()-start)
