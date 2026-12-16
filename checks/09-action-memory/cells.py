"""Enumerate finite group actions, not empirical behavior. Standard library only."""
from collections import Counter
from itertools import permutations,product,combinations
from math import log2,sqrt,fsum
from fractions import Fraction
import json

def parity(p):
    return sum(i>j for i,j in combinations(p,2))%2

def cube():
    return [tuple(2*p[i//2]+(i%2^s[i//2])for i in range(6))
            for p in permutations(range(3))for s in product(range(2),repeat=3)
            if parity(p)==sum(s)%2]

def tetra():
    edges=list(combinations(range(4),2))
    return [tuple(edges.index(tuple(sorted((p[a],p[b]))))for a,b in edges)
            for p in permutations(range(4)) if not parity(p)]

def tips():
    edges=list(permutations(range(4),2))
    return [(tuple(edges.index((p[a],p[b])) for a,b in edges),p)
             for p in permutations(range(4))]

def same(G):return [(g,g)for g in G]
def rates(c,a,s):
    A=sum(a);m=sum(c);N=sum(t*u for t,u in zip(c,s))
    P=[Fraction(t,m)for t in c];Q=[Fraction(t,A)for t in a]
    S=[Fraction(t*u,N)for t,u in zip(c,s)]
    def kl(x,y):return fsum(float(t)*log2(t/u)for t,u in zip(x,y))
    base=log2(A);free=base-kl(P,Q)-kl(P,S)
    equal=base+2*log2(fsum(sqrt(t*u)for t,u in zip(Q,S)))
    B=[t*u//N for t,u in zip(a,s)]
    assert all(i*N==j*k for i,j,k in zip(B,a,s))
    assert abs(free-(log2(m)+fsum(float(p)*log2(b/p) for p,b in zip(P,B))))<1e-11
    assert log2(m)-1e-10<=free<=equal+1e-10<=base+2e-10
    return dict(P=list(map(str,P)),Q=list(map(str,Q)),S=list(map(str,S)),
                maximal=base,variable=free,uniform=equal,incidences=B)

def inspect(G):
    X=range(len(G[0][0]));Y=range(len(G[0][1]))
    assert len(G)==len(set(G))
    assert all({g[i]for g,h in G}==set(X)for i in X)
    assert all({h[i]for g,h in G}==set(Y)for i in Y)
    for a,b in G:
        assert set(a)==set(X) and set(b)==set(Y)
        assert all((tuple(a[i]for i in c),tuple(b[i]for i in d))in G for c,d in G)
    rel={frozenset((g[i],h[j])for g,h in G)for i,j in product(X,Y)}
    assert sum(map(len,rel))==len(X)*len(Y)
    order=sorted(rel,key=sorted)
    words=[[frozenset(y for x,y in R if x==u) for R in order]for u in X]
    assert all(all(row)and sum(map(len,row))==len(Y) for row in words)
    cells=set(w for row in words for w in row)
    families={frozenset(frozenset(h[v] for v in L)for g,h in G)for L in cells}
    assert set.union(*(set(z)for z in families))==cells
    assert sum(map(len,families))==len(cells)
    D=[]
    for F in families:
        a=len(F);s=len(next(iter(F)));c=sum(z in F for z in words[0])
        assert all(len(z)==s for z in F)and c>0
        assert all(sum(z in F for z in row)==c for row in words)
        assert all(len({z in F for z in col})==1 for col in zip(*words))
        assert all(len(X)*c==a*sum(z==w for row in words for z in row)for w in F)
        assert all(sum(v in z for z in F)*len(Y)==a*s for v in Y)
        D.append((s,a,c))
    s,a,c=zip(*sorted(D))
    assert sum(a)==len(cells)and sum(c)==len(rel)
    m=rates(c,a,s)
    return dict(order=len(G),first=len(X),last=len(Y),relations=len(rel),
          dictionary=len(cells),c=c,a=a,s=s,**m)

def widths(n,G):
    words=product(range(6),repeat=n)
    left=set(words);layers=[set() for i in range(n)];attempts=0
    # An orbit's prefixes induce the full list of distinct acceptance sets.
    orbits={}
    for u in product(range(6),repeat=n):
        if u not in left:continue
        full={tuple(p[v]for v in u)for p in G}
        left.difference_update(full)
        for f in full:
            assert f not in orbits
            orbits[f]=u
        for t in range(n):
            w={}
            for x in full:w.setdefault(x[:t],set()).add(x[t:])
            for values in w.values():
                if len(values)<6**(n-t):layers[t].add(frozenset(values))
            attempts+=len(w)
    assert not left and len(orbits)==6**n
    count=[len(z)for z in layers]
    assert count[:2]==[(6**n+9*2**n)//24,(6**n+9*2**n)//8]
    assert count[2:]==[(7*6**k-3*2**k)//4 for k in range(n-2,0,-1)]
    return dict(n=n,width=count,matched=len(orbits),prefixes=attempts)

def compute():
    G=cube()
    modes={'cube':same(G),'tetrahedron_edges':same(tetra()),
           'directed_edge_to_vertex':tips(),'five_labels':same(list(permutations(range(5)))),
           'translations':same([tuple((i+j)%7 for i in range(7))for j in range(7)])}
    cases={n:inspect(g)for n,g in modes.items()}
    a,b=cases['cube'],cases['tetrahedron_edges']
    assert (a['c'],a['a'],a['s'])==((2,1),(6,3),(1,4))
    assert (b['c'],b['a'],b['s'])==((2,2),(6,3),(1,2))
    assert abs(a['variable']-log2(9)+1/3)<1e-10
    assert all(abs(y-3)<1e-10 for y in (a['uniform'],b['uniform'],b['variable']))
    return dict(cases=cases,rotations=[widths(n,G)for n in range(2,7)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without optimization')
    print(json.dumps(compute(),indent=1,sort_keys=True,allow_nan=False))
