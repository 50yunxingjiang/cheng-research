"""Enumerate all binary-state transition functions in tiny read-once models.

At each layer the address can be chosen using the state only. Renaming
the two states or permuting the first address gives equivalent programs.
No assumptions about what the program stores or which addresses it reports.
"""
from itertools import product, combinations
from functools import lru_cache
import json

def tiny(n,t,adaptive):
    assert 2<=t<=n and 3<=n<=4 and t<=3
    words=list(product(range(n),repeat=n))
    full=(1<<len(words))-1
    def mask(predicate):
        return sum(1<<i for i,x in enumerate(words) if predicate(x))
    # For each tape encode whether its current state is 1 as a bit.
    # Put the first tape in state 0 to remove complementation symmetry.
    answers=[[mask(lambda x:x[a]==y) for y in range(n)] for a in range(n)]
    def splits(zero,a,one,b):
        parts=[p for c,j in ((zero,a),(one,b)) for r in answers[j]
                 if (p:=(c&r)) and not p&1]
        return tuple(sum(vals) for vals in product(*[(0,p) for p in parts]))
    @lru_cache(None)
    def legal(seen,state,at):
        if not adaptive or at==0:return (at,)
        if not state:return (at,)
        return tuple(i for i in range(n) if not seen[i]&state)
    @lru_cache(None)
    def address_data(h):
        return tuple(mask(lambda x:len({x[i] for i in pos})==1)
                     for pos in combinations(range(n),h))
    @lru_cache(None)
    def name_data(seen,h):
        # Unread addresses never contribute to name success.
        return tuple(
            sum(1<<ix for ix,x in enumerate(words)
                if sum((seen[i]>>ix)&1 for i in range(n) if x[i]==y)>=h)
            for y in range(n))
    def value(z,events):
        return max((z&v).bit_count() for v in events)+max(((full^z)&v).bit_count() for v in events)
    def extend(seen,z,at):
        zero=full^z
        for a in legal(seen,zero,at):
            for b in legal(seen,z,at):
                # Every reader may be relabelled so the first address is 0.
                v=list(seen)
                v[a]|=zero
                v[b]|=z
                after=tuple(v)
                yield after, splits(zero,a,z,b)
    prev={((0,)*n,0)}
    stages=[]
    for at in range(t-1):
        prev={(v,k) for seen,z in prev for v,cells in extend(seen,z,at) for k in cells}
        stages.append(len(prev))
    finals={}
    for seen,z in prev:
        for v,cells in extend(seen,z,t-1):
            finals.setdefault(v,set()).update(cells)
    best={}; checked=0
    for v,cells in finals.items():
        assert all(sum(s>>j&1 for s in v)==t for j in range(len(words)))
        checked+=len(cells)
        for h in [2,3]:
            for task,events in [('positions',address_data(h)),('label',name_data(v,h))]:
                key=task+str(h)
                opt=max(value(z,events) for z in cells)
                best[key]=max(best.get(key,0),opt)
    return {'n':n,'T':t,'paths':len(words),'adaptive':adaptive,
            'stages':stages,'finals':checked,'best':best}

if __name__=='__main__':
    out=[]
    for n in (3,4):
        for t in (2,3):
            for a in (False,True):
                z=tiny(n,t,a);out.append(z)
                print(json.dumps(z),flush=True)
            assert all(out[-1]['best'][i]>=x for i,x in out[-2]['best'].items())
