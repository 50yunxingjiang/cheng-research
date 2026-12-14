"""Optimal periods at steps 1 and n. Independent exact checks. No solver needed."""
from collections import Counter
from itertools import combinations,accumulate
from math import gcd
from pathlib import Path
import json

FIVE='012034012034012134012434012434012434012431012431012431012432012434012434012034012034012034312034312034212034212034312034213014213034212034212034312034'
def schedule(n):
    """Return L, T, a function of t. The period is minimal at the optimal window."""
    if type(n) is not int or n<2:raise ValueError('n must be an integer at least 2')
    if n==2:raise ValueError('No proper balanced sequence at steps 1 and 2')
    if n==3:return 5,9,lambda t:(0,1,0,1,2,1,2,0,2)[t%9]
    if n==5:return 6,150,lambda t:int(FIVE[t%150])
    P=n+1
    q=2 if n%2==0 else 3 if P%3 else 5
    T=q*n*n
    if gcd(q,P)==1:
        inv=pow(P,-1,T)
        return P,T,lambda t:(t*inv%T)//(q*n)
    # Here q=5 divides P. Solve t = -2 n r + j P mod T for the orbit and offset.
    assert q==5 and P%5==0
    invr=pow(-2*n,-1,5);invj=pow(P//5,-1,n*n)
    def color(t):
        r=t*invr%5
        j=((t+2*n*r)//5*invj)%(n*n)
        return (r*n*n+j)//(5*n)
    return P,T,color
def visits(n):
    L,T,f=schedule(n)
    word=[f(i)for i in range(T)]
    assert all(0<=c<n for c in word)
    for step in (1,n):
        for r in range(step):
            occurrences=[[]for _ in range(n)]
            for i,v in enumerate(word[r::step]):occurrences[v].append(i)
            orbit=T//step
            for a in occurrences:
                assert len(a)*n==orbit
                assert all(2<=j-i<=L for i,j in zip(a,a[1:]+[a[0]+orbit]))
    if n>3:
        assert all(word[t]!=word[(t+n+2)%T] for t in range(T))
    return T
def graph(q):
    """A set is encoded as a small integer with bit a for offset a."""
    start=(0,1);end=(2**q-1,2**q)
    todo=[start];edges={}
    while todo:
        u=todo.pop()
        if u in edges:continue
        used,prev=u
        edges[u]=[]
        for A in range(1,1<<(q+1)):
            if A&(A>>1) or A&used or A&(prev<<1):continue
            if not ((A|used)&1):continue
            if (A&-A).bit_length()>prev.bit_length():continue
            v=((used|A)>>1,A)
            edges[u].append(v)
            todo.append(v)
    live={end}
    while True:
        new=live|{u for u in edges if any(v in live for v in edges[u])}
        if new==live:break
        live=new
    assert start in live and end in edges
    arcs=[(u,v)for u in live for v in edges[u]if v in live]
    if q<=3:
        assert all(not v[1]&~(1|1<<q)for u,v in arcs)
    if q==4:
        odd=[(u,v)for u,v in arcs if v[1]&10]
        assert set(odd)=={((0,1),(4,9)),((13,16),(15,18))}
        assert all(u[0].bit_count()<=v[0].bit_count() for u,v in arcs)
        assert all(u[0].bit_count()<v[0].bit_count() and (v[1]&10).bit_count()==1 for u,v in odd)
    return [len(live),len(arcs)]
def single(q):
    """All possible position sets of a fixed color containing day zero, n=5."""
    n=5;T=q*25;P=6;L=max(2,P-q)
    points=[0];phase=[[0],[],[],[],[]]
    def search():
        m=len(points);remaining=n*q-m
        if remaining==0:
            g=T-points[-1]
            if g not in (2,3,4,6):return
            if not all(len(h)==q and L*n<=T+h[0]-h[-1]<=P*n for h in phase):return
            if (g+points[1] < 6 or g+points[1]==7 or T-points[-2]<6 or T-points[-2]==7):return
            yield tuple(points)
            return
        # A still unfinished phase must receive its next member within P visits.
        last=min(T-2*remaining,min((u[-1]+P*n if u else P*n-1)for u in phase if len(u)<q))
        for d in (2,3,4,6):
            t=points[-1]+d
            if t>last or t+6*remaining<T:continue
            if m>=2 and (t-points[-2]<6 or t-points[-2]==7):continue
            u=phase[t%n]
            if len(u)==q or u and not L*n<=t-u[-1]<=P*n:continue
            if u and len(u)==q-1 and not L*n<=T+u[0]-t<=P*n:continue
            points.append(t);u.append(t)
            yield from search()
            points.pop();u.pop()
    yield from search()
def shapes5(q):
    T=25*q;seen=set();anchored=0
    for word in single(q):
        anchored+=1
        gaps=tuple(y-x for x,y in zip(word,word[1:]+(T,)))
        seen.add(min(gaps[i:]+gaps[:i] for i in range(len(gaps))))
    masks=[sum(1<<t for t in accumulate([0]+list(a[:-1]))) for a in sorted(seen)]
    return anchored,masks
def bit_positions(u):
    while u:
        b=u&-u
        yield b.bit_length()-1
        u-=b
def five():
    count4,z4=shapes5(4)
    half=min(max(Counter(t%2 for t in bit_positions(a)).values())for a in z4)
    assert half*3>50
    count5,roots=shapes5(5)
    T=125;full=(1<<T)-1
    choices=set()
    for root in roots:
        for t in range(T):choices.add(((root<<t)|(root>>(T-t)))&full)
    catalogue=sorted(choices)
    by_index=[0]*T
    for i,word in enumerate(catalogue):
        assert word.bit_count()==25
        for t in bit_positions(word):by_index[t]|=(1<<i)
    def exclude(pool,word):
        for t in bit_positions(word):pool&=~by_index[t]
        return pool
    all_ids=(1<<len(catalogue))-1
    available=[exclude(all_ids,word)for word in catalogue]
    calls=Counter()
    def tile(U,pool):
        calls[U.bit_count()]+=1
        if not U:return True
        if not pool:return False
        candidates=pool
        for t in bit_positions(U):
            these=pool&by_index[t]
            if not these:return False
            if these.bit_count()<candidates.bit_count():candidates=these
        return any(tile(U^catalogue[k],pool&available[k])for k in bit_positions(candidates))
    # Translate one color to its canonical representative. Other colors need no labels.
    assert not any(tile(full^z,exclude(all_ids,z)) for z in roots)
    return dict(anchored=[count4,count5],classes=[len(z4),len(roots)],parity=half,
                translates=len(choices),calls={str(k):v for k,v in sorted(calls.items())})
def main():
    if not __debug__:raise SystemExit('Run with assertions enabled')
    G={str(q):graph(q)for q in [2,3,4]}
    tests=five()
    print(G,tests,flush=True)
    try:schedule(2)
    except ValueError:pass
    else:raise AssertionError('two colors must fail')
    selected=list(range(3,121))+[149,179,209]
    days=sum(visits(n)for n in selected)
    results=dict(states=G,five=tests,dimensions=selected,days=days)
    path=Path(__file__).with_name('minimal.json')
    if path.exists():assert json.loads(path.read_bytes())==results
    else:
        with path.open('x',encoding='utf8',newline='\n')as f:json.dump(results,f,indent=2);f.write('\n')
    print('Verified all circular gaps',len(selected),days,flush=True)
if __name__=='__main__':main()
