"""A 100-item witness: 2,551 mutually incompatible old records.

Coordinates below use integers in millionths. The common future observation
is the vector of coordinatewise midpoints of the two retained sublists.
"""
from stairs import Steps
from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from hashlib import sha256
import json
from functools import lru_cache

def audit():
    unit=10**6
    n=k=50
    step=2*unit
    limit=100*unit+unit//2
    h=unit//2+1
    M=n*step+h
    records = []
    checks = Counter()
    digest=sha256()
    p=Steps(100,50,M,0,unit,unit//4)
    empty=Steps(100,50,limit,0,unit,unit//4)
    assert empty.states == 1 and empty.encode([0]*100)==b""
    for r in range(k):
        for t in range(n+1+int(r==0)):
            x = tuple(i*step + ((i+t)//(n+1))*h for i in range(n+1))
            allvalues = (0,)*r + x + (M,)*(k-1-r)
            assert 0 <= min(allvalues) and max(allvalues) <= M
            key=p.encode(allvalues)
            assert len(key)==2
            digest.update(key)
            records.append((r, t, key, x[1:], x[:-1],
                           (0,)*r+(x[0],)+(M,)*(k-1-r),
                           (0,)*r+(x[-1],)+(M,)*(k-1-r)))
    assert sorted(int.from_bytes(rec[2],"little") for rec in records)==list(range(p.states))
    @lru_cache(None)
    def compatible(a,b):
        return all(abs(u-v)<=step for u,v in zip(a,b,strict=True))
    for first,second in combinations(records,2):
        r,t,a,s1,_,d1,_=first
        u,w,b,s2,e2,d2,g2=second
        if r==u:
            assert t < w and compatible(s1,e2)
            assert g2[r]-d1[r] > limit
            checks["within"]+=1
        else:
            assert u > r and compatible(s1,s2)
            assert d1[r+1]-d2[r+1] > limit
            checks["across"]+=1
        assert a!=b
    # Exercise the decoder on a full cycle of neighbors, closing the cycle.
    for i,first in enumerate(records):
        second=records[(i+1)%len(records)]
        same=first[0]==second[0]
        now=[F(s+t,2) for s,t in zip(first[3],second[4] if same else second[3])]
        for rec,deleted in ((first,first[5]),(second,second[6] if same else second[5])):
            est=p.recover(rec[2],now)
            assert max(abs(t-y) for t,y in zip(est,deleted,strict=True)) <= F(limit,2)
            checks["decoded"]+=1
    total=checks["within"]+checks["across"]
    assert total==len(records)*(len(records)-1)//2
    return dict(m=100,k=50,limit=limit,range=M,scale=unit,old_bits=empty.bits,
                bits=p.bits,states=len(records),pairs=total,checks=dict(checks),
                record_sha256=digest.hexdigest())

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(audit(),sort_keys=True,indent=2))
