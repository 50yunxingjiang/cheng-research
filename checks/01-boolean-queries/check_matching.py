"""Finite challenges for the two-batch proof. These do not replace the asymptotic proof."""
from itertools import combinations, product
from functools import lru_cache
from math import log2
from collections import Counter
import json
from pathlib import Path

def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b
def rank(cols):
    pivots={}
    for value in cols:
        while value:
            p=value.bit_length()-1
            if p not in pivots:pivots[p]=value;break
            value^=pivots[p]
    return len(pivots)
def separating(s):
    labels=list(combinations(range(s),2));ok=tight=0
    # All sets of distinct binary rows, including disconnected witness forests.
    adj=[[(u,u^(1<<i))for u in range(1<<s)if not u>>i&1]for i in range(s)]
    for mask in range(1<<(1<<s)):
        if mask.bit_count()<s+1:continue
        w=[[q for q in f if all(mask>>j&1 for j in q)]for f in adj]
        if not all(w):continue
        ok+=1
        r=mask.bit_count()-1-s
        rel=[];stars=[]
        for i,P in enumerate(w):
            if len(P)<2:continue
            a,b=P[0];c,d=P[1]
            row=(a,b,c,d);assert len(set(row))==4
            rel.append(sum(1<<k for k in row))
            star=sum(1<<h for h,(u,v)in enumerate(labels)
                     if sum(((t>>u)&(t>>v)&1)for t in row)%2)
            assert star and all(i in labels[h]for h in bits(star))
            stars.append(star)
        assert len(stars)<=2*rank(stars)<=2*rank(rel)<=2*r
        if r and len(stars)==2*r:tight+=1
    return ok,tight

def components(adj,mask):
    while mask:
        seen=0;frontier=mask&-mask
        while frontier:
            v=frontier&-frontier
            j=v.bit_length()-1
            seen|=v
            frontier=(frontier|adj[j])&mask&~seen
        mask^=seen
        yield seen
def graphs(k):
    edges=list(combinations(range(k),2))
    full=(1<<k)-1;cases=0
    for z in range(1<<len(edges)):
        adj=[0]*k
        for p in bits(z):
            a,b=edges[p];adj[a]|=1<<b;adj[b]|=1<<a
        @lru_cache(None)
        def match(M):
            if not M:return 0
            i=next(bits(M));B=M^(1<<i)
            return max([match(B)]+[1+match(B^(1<<v))for v in bits(B&adj[i])])
        goal=2*match(full)
        minscore=2*k
        for rest in range(full+1):
            c=tuple(components(adj,rest))
            w=2*(k-rest.bit_count())+rest.bit_count()
            value=w-sum(t.bit_count()%2 for t in c)
            if value<minscore:minscore=value
            if value==goal:assert w-len(c)<=goal
        assert minscore==goal
        cases+=1
    return cases

def histories():
    # Exhaust all Boolean tables on the 16 even points of five coordinates.
    n=5
    even=[x for x in range(1<<n)if x.bit_count()%2==0]
    odd=[x for x in range(1<<n)if x not in even]
    invert={x:i for i,x in enumerate(even)}
    pairs=list(combinations(range(n),2))
    translations={(i,j):[invert[v^(1<<i)^(1<<j)]for v in even]for i,j in pairs}
    table={}
    for pair,perm in translations.items():
        i=pair[0]
        positions=[invert[x^(1<<i)]for x in odd]
        combos=[]
        matching=[(a,b)for a,b in enumerate(perm) if a<b]
        for mask in range(256):
            delta=sum((1<<u)+(1<<v)for k,(u,v)in enumerate(matching)if mask>>k&1)
            cut=sum(1<<k for k,t in enumerate(positions)if delta>>t&1)
            combos.append((delta,cut))
        table[pair]=(matching,combos)
    trees=[[(0,1),(1,2),(2,3),(3,4)],[(0,1),(0,2),(0,3),(3,4)],[(0,1),(0,2),(0,3),(0,4)]]
    trees.extend([[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(1,2)]])
    verified=0;multi=0;separate=0;distance=0
    for code in range(1<<len(even)):
        images={}
        for pair,(paths,values)in table.items():
            idx=sum(1<<j for j,(a,b)in enumerate(paths)if ((code>>a)^(code>>b))&1)
            images[pair]=values[idx]
        for edges in trees:
            cuts=[images[p][1]for p in edges]
            if not all(cuts):continue
            adj=[sum(1<<i for i,b in enumerate(cuts) if a&b)for a in cuts]
            groups=list(components(adj,(1<<len(edges))-1))
            verified+=1
            if len(groups)>1:multi+=1
            for C,D in combinations(groups,2):
                for j,k in product(bits(C),bits(D)):
                    left,right=edges[j],edges[k]
                    a=images[left][0];b=images[right][0]
                    assert not (a&b)
                    assert all(a>>h&1 for i in bits(a)for h in [translations[right][i]])
                    assert all(b>>h&1 for i in bits(b)for h in [translations[left][i]])
                    separate+=1;distance+=int(set(left).isdisjoint(right))
    assert distance>0 and multi>0
    return verified,multi,separate,distance
def linked():
    # Synthetic path with repeated conflicts on interior edges, external even addresses.
    # Restricted to six candidate coordinates. Addressed linear forms activate prescribed subsets.
    n=6;edges=[(i,i+1)for i in range(5)]
    groups=(((0,2),(1,3,4)),((0,3),(1,2),(4,)),((0,4),(1,3),(2,)))
    cases=0
    for split in groups:
        for part in split:
            bits_=[0]
            for i in range(5):bits_.append(bits_[-1]^(i in part))
            def val(x):return sum(bits_[i]for i in range(n)if x>>i&1)%2
            for x in range(1<<n):
                if x.bit_count()%2==0:continue
                cut={i for i,(u,v)in enumerate(edges) if val(x^(1<<u))!=val(x^(1<<v))}
                assert cut==set(part)
                cases+=1
    return cases
def arithmetic():
    for n in range(23,100001):
        a=(n-1).bit_length();d=(n-a-2)//2
        assert min(1<<a,3*d)>=n
        b=(2*n-1).bit_length()
        assert min(1<<b,3*((n-b-2)//2))>=1.5*n-1.5*log2(n)-7.5
    for n in range(17,23):
        C=n-1;z=C
        for a in [5,4,3]:
            k=n-a;d=(k-2)//2;L=1<<a
            fmin=max(0,L-(C+z)//2)
            if L>C or fmin>=d or (a==3 and z<=1 and L-1>=d):z=min(z,C-3*d)
            if z<0:break
            if k%2 and z<=1: # Every internal pair can be reserved, at most one slice is irregular.
                if any(3*((n-b-2)//2)>C and (1<<b)-1>=(n-b-2)//2 for b in range(1,a)):break
        else:raise AssertionError(n)
    return 100000-16
if __name__=='__main__':
    if not __debug__:raise SystemExit('No -O option')
    data={'separators':[separating(i)for i in range(1,5)],'graphs':sum(graphs(i)for i in range(7)),
          'tables':histories(),'linear':linked(),'dimensions':arithmetic()}
    print(data)
    output=Path(__file__).with_name('matching-v2.json')
    if output.exists():assert json.loads(output.read_bytes())==json.loads(json.dumps(data))
    else:
        with output.open('x',encoding='utf8',newline='\n')as f:json.dump(data,f,indent=2);f.write('\n')
