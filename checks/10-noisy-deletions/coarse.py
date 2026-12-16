"""Three encodings of an ordered integer bag. Only the chosen one persists."""
from itertools import groupby
from collections import defaultdict
from digits import Digits, require
import slots
from words import width, syndrome, fill

def runs(seq):
    for h,g in groupby(seq):
        yield h,sum(1 for _ in g)

def modulus(group):
    # If u and v are stored and u+d matches v modulo p for |d| <= 2,
    # it must also match it exactly. The cap affects only this shortcut.
    values = set(group)
    if len(values) == 1:
        return 3
    for p in range(4,9+4*len(group)**2):
        labels = {z%p:z for z in values}
        if len(labels) != len(values):
            continue
        if all(labels.get((z+d)%p,z+d) == z+d for z in values for d in (-2,-1,1,2)):
            return p
    return None

def dims(m,K):
    b = slots.dimensions(m,K)
    return b, (K-1+2*m)//(1<<b)+1

def phase(w,old,K,n):
    m = len(old)
    b,H = dims(m,K)
    base = 1<<b
    if base <= 2*m:
        return False
    banned = {(r-z)%base for z in old for r in (0,base-1)}
    c = next(i for i in range(2*m+1) if i not in banned)
    w.put(c,2*m+1)
    bins = [(x+c) >> b for x in old]
    w.bag(bins,H)
    words = []
    for h,t in runs(bins):
        low = [old[i]+c-h*base for i in range(len(words),len(words)+t)]
        p = modulus(low)
        if p is None:
            return False
        if t > 1:
            w.natural(p-3)
        seq = sorted(low,key=lambda z:z%p)
        w.bag([x%p for x in seq],p)
        words.extend(seq)
    for v in syndrome(words,b,m-n):
        w.put(v,base)
    return True

def phase_read(w,m,K,now):
    b,H = dims(m,K)
    base = 1<<b
    require(base > 2*m)
    c = w.get(2*m+1)
    bins = w.multiset(m,H)
    info = {}
    offset = 0
    for h,t in runs(bins):
        p = 3+w.next_int((8+4*t*t).bit_length()) if t>1 else 3
        require(p <= 8+4*t*t)
        labels = defaultdict(list)
        for i,v in enumerate(w.multiset(t,p)):
            labels[v].append(offset+i)
        info[h] = p,labels
        offset += t
    low = [None]*m
    for y in sorted(now):
        h,x = divmod(y+c,base)
        require(h in info)
        p,labels = info[h]
        for z in (x-1,x,x+1):
            if 0 <= z < base and labels[z%p]:
                low[labels[z%p].pop()] = z
                break
        else:
            raise ValueError("no survivor in phase")
    solved = fill(low,b,[w.get(base) for _ in range(m-len(now))])
    result = sorted(h*base+z-c for h,z in zip(bins,solved))
    require(0 <= result[0] and result[-1] < K)
    return result

def encode(w,old,K,n,force=None):
    require(0 < n < len(old) and 0 <= old[0] and old[-1] < K)
    r = Digits()
    r.bag(old,K)
    choices = [(0,r)]
    a = Digits()
    if phase(a,old,K,n):
        choices.append((1,a))
    # A short direct record can avoid the more expensive construction.
    # Skip the directory only if the entire record already costs <= 6m
    # bits or its erasure checks alone would not fit in the current best.
    m = len(old)
    best = min(x.bits() for _,x in choices)
    need = (m-n)*width(m,slots.dimensions(m,K))
    if (best > 6*m and need < best) or force == 2:
        a = Digits()
        slots.encode(a,old,K,n)
        choices.append((2,a))
    if force is not None:
        choices = [t for t in choices if t[0] == force]
    require(choices, "encoding unavailable for these parameters")
    index,val = min(choices,key=lambda t:t[1].radix)
    w.put(index,3)
    w.put(val.v,val.radix)
    return ("sorted","phase","slots")[index]

def decode(w,m,K,now):
    branch = w.get(3)
    if branch == 0:
        return w.multiset(m,K)
    if branch == 1:
        return phase_read(w,m,K,now)
    return slots.decode(w,m,K,now)
