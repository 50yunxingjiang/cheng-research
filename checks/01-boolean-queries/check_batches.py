"""Finite checks of the clean first-batch upper bound. Uses a quotient with one bit removed by parity."""
from itertools import combinations, product
from collections import Counter
from math import log2
import random
from functools import lru_cache
from check_matching import components
def join(i,j):return (1<<i)^(1<<j)
def permute(w,d,M):
    return sum(((w>>(x^d))&1)<<x for x in range(M))
def all_forests(m):
    graph=list(combinations(range(m),2))
    for q in range(m):
        for g in combinations(graph,q):
            conn=[{i}for i in range(m)]
            for i,j in g:
                if j in conn[i]:break
                z=conn[i]|conn[j]
                for v in z:conn[v]=z
            else:yield g,[C for i,C in enumerate(conn)if i==min(C)]
def check_forest(m,u,forest,comp,diffs,allmask):
    h=len(comp);f=len(forest);assert f==m-h
    for C in comp:
        directions=[join(a,b)>>1 for a,b in forest if a in C]
        for i,j in combinations(directions,2):
            assert not (diffs[i]&diffs[j])
            assert permute(diffs[i],j,allmask.bit_length())==diffs[i]
            assert permute(diffs[j],i,allmask.bit_length())==diffs[j]
    assert all(diffs[join(a,b)>>1].bit_count()*(1<<(u+2*h-2))>=allmask.bit_length()for a,b in forest)
    assert f<=2**(u+2*h-2)
def selector(w,m,u):
    M=1<<(m+u-1);bits=(1<<M)-1
    # g_i takes even input shifted by representative i, in parity-compressed coordinates.
    g=[permute(w,(1<<i)>>1,M) for i in range(m+u)]
    if len(set(g))!=len(g):return None
    edges=list(combinations(range(m),2))
    cuts={(a,b):g[a]^g[b] for a,b in edges}
    selected=bits
    for j in reversed(range(M)):
        if all((selected^(1<<j))&c for c in cuts.values()):selected^=1<<j
    witnesses={j:[p for p,c in cuts.items() if (c&selected)==1<<j]for j in range(M)if selected>>j&1}
    assert all(witnesses.values())
    s=selected.bit_count();r=m-1-s
    extra=[j for j,p in witnesses.items() if len(p)>1]
    repeats=len(extra)
    assert repeats<=2*r
    active=sorted(p[0]for p in witnesses.values()if len(p)==1)
    # Each element is a forest edge. A graph adjacency means there is a common test.
    adj=[sum(1<<j for j,b in enumerate(active)if a!=b and cuts[a]&cuts[b])for a in active]
    @lru_cache(None)
    def match(mask):
        if not mask:return ()
        i=(mask&-mask).bit_length()-1;mask^=1<<i
        best=match(mask)
        options=mask&adj[i]
        while options:
            j=(options&-options).bit_length()-1
            candidate=((i,j),)+match(mask^(1<<j))
            if len(candidate)>len(best):best=candidate
            options^=1<<j
        return best
    full=(1<<len(active))-1
    solution=match(full);nu=len(solution);singles=set(active)
    for i,j in solution:
        common=cuts[active[i]]&cuts[active[j]]
        extra.append((common&-common).bit_length()-1)
        singles.remove(active[i]);singles.remove(active[j])
    for a in sorted(singles):extra.append((cuts[a]&selected).bit_length()-1)
    length=2*s+len(extra)
    assert all(2*(v&selected).bit_count()+sum(v>>x&1 for x in extra)>=3 for v in cuts.values())
    n=2*m+u
    assert length==3*s-nu and length<=1.5*n-2-log2(n)/2+1e-12
    for J in range(full+1):
        H=full^J
        groups=list(components(adj,J))
        if 2*H.bit_count()+J.bit_count()-sum(c.bit_count()%2 for c in groups)==2*nu:break
    else:raise AssertionError('matching certificate absent')
    representatives=[active[(c&-c).bit_length()-1] for c in groups]
    h=m-J.bit_count();b=J.bit_count()-len(representatives)
    assert 2*H.bit_count()+b<=2*nu
    assert not any(cuts[i]&cuts[j] for i,j in combinations(representatives,2))
    assert all(cuts[i].bit_count()*(1<<(u+2*h-2+b))>=M for i in representatives)
    assert len(representatives)<=2**(u+2*h-2+b)
    return (len(representatives),r,repeats,length)
def check_small():
    seen=Counter()
    for m in range(2,6):
        M=1<<(m-1)
        # Complement is equivalent, so retain the zero value at the origin.
        for w in range(0,1<<M,2):
            v=selector(w,m,0)
            if v:seen[m]+=1
    print('irredundant domain, half by output symmetry',sorted(seen.items()))
def check_trees():
    # A path on four vertices and two extra independently varying address bits.
    # Enumerate all 8-entry base tables with disjoint *shifted* edge supports.
    forest=((0,1),(1,2),(2,3))
    def compatible(w):
        g=[permute(w,(1<<j)>>1,8)for j in range(4)]
        pairs=[g[a]^g[b]for a,b in forest]
        return not any(u&v for u,v in combinations(pairs,2))
    local=[w for w in range(256)if compatible(w)]
    n=0
    for parts in product(local,repeat=4):
        w=sum(a<<(8*i)for i,a in enumerate(parts))
        if len({permute(w,(1<<i)>>1,32)for i in range(6)})!=6:continue
        dirs={join(a,b)>>1 for a,b in forest}
        diffs={d:w^permute(w,d,32)for d in dirs}
        check_forest(4,2,forest,[set(range(4))],diffs,(1<<32)-1);n+=1
    print('path slices, admissible tables',len(local),n)
    assert (len(local),n)==(8,960)
def large_tests():
    rng=random.Random(133716)
    totals=Counter()
    for m in range(2,10):
        for u in range(0,min(3,10-m)):
            M=1<<(m+u-1)
            for _ in range(100):
                record=selector(rng.getrandbits(M),m,u)
                if record:totals[(m,u)]+=1
    for n in range(17,100001):
        a=(2*n-1).bit_length()
        d=(n-a-2)//2
        assert max(n,3*d)<=1.5*n-2-log2(n)/2
    print('admissible random tables, dimensions in integer check',sum(totals.values()),100000-17+1)
if __name__=='__main__':
    check_small();check_trees();large_tests()
