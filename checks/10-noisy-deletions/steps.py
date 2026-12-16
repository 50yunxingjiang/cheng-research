"""Verify the exact and near-exact single- and multi-deletion protocols.

Every pair in each constructed clique is checked directly for a common
later reading and separated deleted extremes. All bytes are then decoded.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as bags, product
from collections import Counter
from random import Random
import json
from stairs import Steps
from one import One
from relay import Relay

def multigroup(p):
    l = p.n+1
    h = min(p.lam,p.A)/p.b
    assert h > p.eps
    for r in range(p.k):
        for s in range(l*p.b+int(r==0)):
            chain = [p.old+i*p.lam+h*((i+s)//l) for i in range(l)]
            yield r,chain

def main():
    counts = Counter()
    def one(p,q,past,now,loss):
        code = p.encode(past)
        rec = q.encode(past)
        assert 0 <= code < p.states
        assert q.index(past)==q.slow(past)==int.from_bytes(rec,"little")
        low,high = p.interval(code,now)
        a,b = q.interval(rec,now)
        assert low <= loss <= high and high-low <= 2*p.goal
        assert a <= loss <= b and b-a <= 2*q.goal
        counts["single_"+p.branch]+=1

    def check(p,record,now,left,right):
        assert len(left) == len(right) == p.k
        actual = p.interval(record,now)
        assert actual == sorted(actual)
        for (lo,hi),a,b in zip(actual,left,right):
            assert 0 <= lo <= a <= b <= hi <= p.B
            assert hi-lo <= 2*p.goal

    def pair(p,old,other,s,t):
        # s, t are the selected n surviving positions.
        new = [(old[u]+other[v])/2 for u,v in zip(s,t,strict=True)]
        assert all(abs(old[u]-other[v])<=p.lam for u,v in zip(s,t))
        left = [z-p.old for i,z in enumerate(old) if i not in s]
        right = [z+p.old for i,z in enumerate(other) if i not in t]
        assert any(b-a > 2*p.goal for a,b in zip(left,right,strict=True))
        for row,loss in ((old,left),(other,right)):
            record = p.encode(row)
            check(p,record,new,loss,loss)
        counts["clique_pairs"] += 1

    for n,k in ((1,1),(1,4),(2,2),(3,3),(7,2),(4,5)):
        for A in (F(1,2),F(50001,100000),F(1),F(3,2),F(2),F(20001,10000)):
            eta=F(1,4)
            p=Steps(n+k,k,2*n+A+2*eta,eta,1-eta,F(1,4))
            if not p.b or not p.proved_exact:
                continue
            rows=[]
            for r,chain in multigroup(p):
                x=[eta]*r+chain+[eta+p.M]*(k-1-r)
                rows.append((r,x))
            assert len(rows)==p.states
            assert {p.index(x) for _,x in rows} == set(range(p.states))
            for (r,x),(t,y) in combinations(rows,2):
                def survivors(j,start):
                    return set(range(j+start,j+start+n))
                if r==t:
                    pair(p,x,y,sorted(survivors(r,1)),sorted(survivors(t,0)))
                else:
                    pair(p,y,x,sorted(survivors(t,1)),sorted(survivors(r,1)))
            counts["multi_cliques"]+=1

    # Direct independent evaluation of all possible small latent variations.
    for m,n,B,e,d,r in [(3,1,5,0,2,"1/4"),(4,2,7,0,1,"1/2"),
                        (5,2,5,"1/2","1/4","1/8"), (5,3,5,0,"1/2","1/2"),
                        (6,1,4,0,1,"1/3"),(5,4,5,0,"1/2","1/7")]:
        p=Steps(m,m-n,B,e,d,r)
        for x in bags(range(0,B+1),m):
            rec=p.encode(x)
            options={}
            for a in set(x):
                options[a]=[y for y in range(-2,B+3)
                            if max(0,a-p.old,y-p.new)<=min(B,a+p.old,y+p.new)]
            for keep in combinations(range(m),n):
                erased=[v for j,v in enumerate(x) if j not in keep]
                lower=[max(0,t-p.old) for t in erased]
                upper=[min(B,t+p.old) for t in erased]
                for now in product(*(options[x[j]] for j in keep)):
                    check(p,rec,now,lower,upper)
                    counts["multi_histories"]+=1

    for m in range(2,9):
        for eps in (F(1,3),F(2,3),F(1),F(5,4),F(12,5),F(11)):
            for A in (F(1,2),F(1),F(13,10),F(7,4),F(2),F(41,20),F(5,2),F(3),F(4)):
                eta=F(1,5)
                q=Relay(m,(m-1)+A+2*eta,eta,F(1,2)-eta,eps/2)
                if not q.proved_exact or q.limit==0:
                    continue
                rows=list(q.clique())
                assert len(rows)==q.states and list(map(q.index,rows))==list(range(q.states))
                for x,y in combinations(rows,2):
                    assert x[0]>=q.old and y[-1]<=q.B-q.old
                    assert max(abs(v-u)for v,u in zip(x[1:],y[:-1]))<=q.lam
                    assert y[-1]-x[0]>q.P
                    now=[(v+u)/2 for v,u in zip(x[1:],y[:-1])]
                    l,h=q.interval(q.encode(x),now)
                    assert l<=x[0]-eta<=h
                    l,h=q.interval(q.encode(y),now)
                    assert l<=y[-1]+eta<=h
                    counts["relay_pairs"]+=1
                counts["relay_cliques"]+=1
                counts["beyond_two"]+=int(A>2*q.lam)

    rng=Random(161226)
    for j in range(5300):
        m=rng.randrange(2,18)
        eta=F(rng.randint(0,2),rng.randint(1,6))
        delta=F(rng.randint(0,3),rng.randint(1,5))
        lam=2*(eta+delta)
        eps=rng.choice([F(1,10**12),F(1,2),F(1),F(4),F(300),F(1,37)])
        B=rng.choice([1,20,200,10**10, (m-1)*lam+2*eta+lam*F(rng.randrange(1,21),10)+eps])
        p=One(m,B,eta,delta,eps/2)
        q=Relay(m,B,eta,delta,eps/2)
        orig=[rng.choice([F(0),F(B),F(rng.randrange(1001),1000)*B]) for _ in range(m)]
        drop=rng.randrange(m)
        past=[v+eta*rng.choice([-1,0,1]) for v in orig]
        now=[v+delta*rng.choice([-1,0,1]) for i,v in enumerate(orig) if i!=drop]
        rng.shuffle(past)
        rng.shuffle(now)
        one(p,q,past,now,orig[drop])
        if p.branch == "two":
            counts["two_long" if p.encode(past)>=p.short else "two_compact"]+=1
        k=rng.randrange(1,m)
        B=(m-k)*lam+2*eta+eps+F(rng.randint(1,20),20)*lam
        d=Steps(m,k,B,eta,delta,eps/2)
        truth=[F(rng.randint(0,40),40)*B for _ in range(m)]
        old=[v+eta*rng.choice([-1,0,1]) for v in truth]
        gone=set(rng.sample(range(m),k))
        erased=sorted(truth[i] for i in gone)
        new=[v+delta*rng.choice([-1,0,1]) for i,v in enumerate(truth) if i not in gone]
        assert d.encode(old)==d.encode(old[::-1])
        check(d,d.encode(old),new,erased,erased)
        counts["multi_random"]+=1

    if set(("single_constant","single_stairs","single_total","single_two",
            "two_compact","two_long")) - counts.keys():
        raise AssertionError(counts)
    return dict(counts)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    print(json.dumps(main(),indent=2,sort_keys=True))
