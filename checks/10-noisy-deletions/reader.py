"""Noisy deletions from unordered real-valued records.

The public inputs are a Problem and the later observation. Decode reads only
these inputs and the packed bytes, without access to the original values.
All calculations that can change a cell or a bound use exact arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import groupby
from dataclasses import dataclass
from math import ceil
from digits import require, Digits
import coarse, translation

def exact(x):
    if isinstance(x,bool) or not isinstance(x,(int,F,str)):
        raise TypeError("use an integer, Fraction or rational string")
    return F(x)

@dataclass(frozen=True)
class Problem:
    m: int
    k: int
    B: F
    old: F
    new: F
    extra: F

    def __post_init__(self):
        require(type(self.m) is int and type(self.k) is int and 0 < self.k < self.m, "counts")
        for name in ("B","old","new","extra"):
            object.__setattr__(self,name,exact(getattr(self,name)))
        require(self.B > 0 and min(self.old,self.new) >= 0 and self.extra > 0, "scales")

    @property
    def n(self):
        return self.m-self.k

    @property
    def gamma(self):
        return self.old+self.new

    @property
    def goal(self):
        return min(self.B/2,self.old+self.n*self.gamma)+self.extra

class Grid:
    def __init__(self,p):
        self.p = p
        self.L = max(1,ceil(p.gamma/p.extra))
        self.g = max(p.gamma,(p.n*p.gamma+p.extra)/(p.n+1))
        self.h = 2*self.g/self.L
        self.F = (p.B-2*p.old)//self.h
        self.w = max(1,p.n//2)
        self.unit = self.w*self.L
        self.K = 1+self.F//self.unit
        require(self.K > 0)

    def past(self,x):
        a = min(self.p.B-self.p.old,max(exact(x),self.p.old))
        return (a-self.p.old)//self.h

    def side(self,y):
        return (exact(y)-self.p.old-self.g)//self.h

    def coarse(self,a):
        return min(self.K-1,max(0,a//self.unit))

def runs(keys):
    at = 0
    for key,items in groupby(keys):
        size = sum(1 for _ in items)
        yield key,at,at+size
        at += size

def identify(g,z):
    counts = Counter(z)
    return [any(counts[h] >= g.w for h in (v-1,v,v+1)) for v in z]

def windows(g,A,flag):
    n = g.p.n
    marks = [(x-i,flag[i]) if x is not None else None for i,x in enumerate(A)]
    out = []
    if g.L == 1:
        return out
    for key,u,v in runs(marks):
        if key is None or v-u <= n:
            continue
        for t in range(u+n,v,n+1):
            # A long run gets a pin at the END of every complete block.
            out.append((t-n,t,min(t+n+1,v),v-u>n+1))
    return out

def starts(segments):
    return [a-j*(b-a) for j,(a,b,_,_) in enumerate(segments)]

def write_position(g,w,A,z,segments,force):
    m,n = g.p.m,g.p.n
    j = len(segments)
    if g.L > 1:
        w.put(j,1+m//(n+1))
    if not j:
        return coarse.encode(w,z,g.K,n,force)
    cuts = starts(segments)
    d = m-n*j
    w.subset(cuts,d)
    i = 0
    compact = []
    for k in range(d):
        compact.append(z[i])
        if k in cuts:
            w.put(A[i]%g.w,g.w)
            i += n
        i += 1
    require(i == m and len(set(cuts)) == j)
    a,b = Digits(),Digits()
    a.bag(compact,g.K)
    translation.write(b,compact,g.K,4)
    short = b.radix < a.radix
    choice = b if short else a
    w.put(int(short),2)
    w.put(choice.v,choice.radix)
    return "translated" if short else "collapsed"

def read_position(g,w,now):
    m,n = g.p.m,g.p.n
    j = w.get(1+m//(n+1)) if g.L > 1 else 0
    if not j:
        return coarse.decode(w,m,g.K,now), []
    d = m-n*j
    cuts = w.pick(j,d)
    offsets = {k:w.get(g.w) for k in cuts}
    compact = translation.read(w,d,g.K,now[0],4) if w.get(2) else w.multiset(d,g.K)
    z = []
    for k,v in enumerate(compact):
        z.append(v)
        if k in offsets:
            z.extend(v+(offsets[k]+i)//g.w for i in range(1,n+1))
    require(len(z) == m and z == sorted(z) and z[-1] < g.K)
    return z,cuts

def partition(g,w,z,x=None):
    writing = x is not None
    m,L,W = g.p.m,g.L,g.w
    lo = [v*g.unit for v in z]
    hi = [min(g.F,l+g.unit-1) for l in lo]
    A = [None]*m
    seen = identify(g,z)
    for h,u,v in runs(z):
        size = v-u
        if seen[u]:
            if writing:
                local = [a//L-h*W for a in x[u:v]]
                w.bag(local,W)
            else:
                local = w.multiset(size,W)
            for i,part in enumerate(local,u):
                A[i] = h*W+part
                lo[i] = L*A[i]
                hi[i] = min(g.F,lo[i]+L-1)
        else:
            require(size < W)
            if writing:
                chosen = [a//L-h*W for a in x[u:v]]
                hole = next(i for i in range(size+1) if i not in chosen)
                rank = sum(y < hole for y in chosen)
                w.put(hole,size+1)
                w.put(rank,size+1)
            else:
                hole = w.get(size+1)
                rank = w.get(size+1)
            stop = L*(h*W+hole)
            for i in range(u,v):
                if i < u+rank:
                    hi[i] = min(hi[i],stop-1)
                else:
                    lo[i] = max(lo[i],stop+L)
    last = g.F%L
    flag = [False]*m
    if last < L-1:
        for i,v in enumerate(A):
            if v is None:
                continue
            if writing:
                flag[i] = x[i]%L > last
                w.put(int(flag[i]),2)
            else:
                flag[i] = bool(w.get(2))
            if flag[i]:
                lo[i] = max(lo[i],v*L+last+1)
            else:
                hi[i] = min(hi[i],v*L+last)
    return A,flag,lo,hi

def refine(g,w,A,segments,lo,hi,x=None):
    # Encode a common comparison threshold for each complete window.
    writing = x is not None
    L,J = g.L,len(segments)
    G = g.F//L-g.p.n*J
    require(G >= 0)
    P = L if G else 1+g.F%L
    X = (P-1)//max(2,P.bit_length()-1)+1
    pivots = [0]*J
    groups = []
    large = []
    tail = None
    for i,(a,b,end,long) in enumerate(segments):
        if writing:
            r,s = x[a]%L,x[b]%L
            require(0 <= r < P and 0 <= s < P)
        if long:
            if writing:
                pivots[i] = s
                w.put(s,P)
            else:
                pivots[i] = w.get(P)
            tail = None
            continue
        if writing:
            drop = r-s >= X
            if X < P:
                w.put(int(drop),2)
        else:
            drop = bool(w.get(2)) if X < P else False
        if drop:
            if writing:
                w.put(r//X,(P-1)//X+1)
                pivots[i] = r//X*X
            else:
                pivots[i] = X*w.get((P-1)//X+1)
            large.append(i)
            tail = None
        else:
            if A[a] != tail:
                groups.append([])
            groups[-1].append(i)
            if writing:
                pivots[i] = r
            tail = A[b]
    for group in groups:
        t = len(group)
        size = P+(t-1)*X
        if writing:
            values = [pivots[i]+j*X for j,i in enumerate(group)]
            w.bag(values,size)
        else:
            values = w.multiset(t,size)
            for j,i in enumerate(group):
                pivots[i] = values[j]-j*X
                require(0 <= pivots[i] < P)
    for j,(a,b,end,long) in enumerate(segments):
        c = pivots[j]
        if P == 1:
            # Last-cell flags already set the entire selected range to zero.
            continue
        for i in range(a,end):
            z = L*A[i]+c
            if (long and i == b) or (not long and j not in large and i == a):
                cmp = 0
            elif writing:
                cmp = int(x[i]>z)-int(x[i]<z)
                w.put(cmp+1,3)
            else:
                cmp = w.get(3)-1
            if cmp >= 0:
                lo[i] = max(lo[i],z+cmp)
            if cmp <= 0:
                hi[i] = min(hi[i],z+cmp)
    for i in range(1,len(lo)):
        lo[i] = max(lo[i],lo[i-1])
    for i in range(len(hi)-1,0,-1):
        hi[i-1] = min(hi[i-1],hi[i])
    require(all(l <= r for l,r in zip(lo,hi)), "empty cell")
    if writing:
        require(all(l <= v <= r for l,r,v in zip(lo,hi,x)))
    return dict(windows=J,slack=G,large=len(large),chains=list(map(len,groups)),
                exact=sum(int(t[-1]) for t in segments),omitted=A.count(None))

def endpoints(g,lo,hi,side):
    # A forward greedy embedding uses survivors as early as possible.
    # Its missing indices are the latest. Reverse greed gives the earliest.
    # We only use outer bounds. The exact envelopes can be narrower.
    m = g.p.m
    def holes(back):
        step = -1 if back else 1
        i = m-1 if back else 0
        used = bytearray(m)
        for low in (reversed(side) if back else side):
            while 0 <= i < m and (hi[i] < low or lo[i] > low+g.L):
                i += step
            require(0 <= i < m, "incompatible observations")
            used[i] = 1
            i += step
        return [j for j,x in enumerate(used) if not x]

    answer = []
    for p,q in zip(holes(True),holes(False),strict=True):
        require(p <= q and hi[q]-lo[p] <= g.p.n*g.L,"diameter")
        left = g.h*lo[p]
        right = min(g.p.B,g.h*(hi[q]+1)+2*g.p.old)
        require(left <= right <= left+2*g.p.goal,"width")
        answer.append((left,right))
    return answer

def pack(p,old,describe=False,force=None):
    require(len(old) == p.m)
    if p.goal >= p.B/2:
        return (b"",dict(bits=0,route="constant")) if describe else b""
    g = Grid(p)
    x = sorted(g.past(v) for v in old)
    z = [i//g.unit for i in x]
    full = [i//g.L for i in x]
    A = [a if take else None for a,take in zip(full,identify(g,z))]
    flag = [u%g.L > g.F%g.L for u in x]
    seg = windows(g,A,flag)
    w = Digits()
    route = write_position(g,w,full,z,seg,force)
    rough = w.bits()
    A,flag,lo,hi = partition(g,w,z,x)
    require(windows(g,A,flag) == seg)
    bands = w.bits()-rough
    info = refine(g,w,A,seg,lo,hi,x)
    if describe:
        return w.bytes(),dict(bits=w.bits(),route=route,location=rough,view=bands,
                              precision=w.bits()-rough-bands,**info)
    return w.bytes()

def recover(p,data,new,intervals=False):
    require(len(new) == p.n and type(data) is bytes)
    if p.goal >= p.B/2:
        require(data == b"")
        return [(F(0),p.B)]*p.k if intervals else [p.B/2]*p.k
    g = Grid(p)
    side = sorted(g.side(t) for t in new)
    w = Digits(data)
    z,cuts = read_position(g,w,[g.coarse(t) for t in side])
    A,flag,lo,hi = partition(g,w,z)
    seg = windows(g,A,flag)
    require(starts(seg) == cuts)
    refine(g,w,A,seg,lo,hi)
    w.check()
    bounds = endpoints(g,lo,hi,side)
    require(len(bounds) == p.k)
    return bounds if intervals else [(a+b)/2 for a,b in bounds]

if __name__ == "__main__":
    p = Problem(7,5,1000000,1,1,"0.000001")
    record,details = pack(p,[5,9,13,230001,230005,230009,720560],True)
    print(record.hex(),details)
    print([str(x) for x in recover(p,record,[10,14])])
