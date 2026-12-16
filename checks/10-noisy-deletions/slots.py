"""Small dictionary for uncertain observations with multiplicities.

We only query the dictionary on its construction domain. A lookup outside
that domain need not signal absence. The matching supplies known erasure
coordinates; it is not an assertion about historical object identity.
"""
from collections import Counter,defaultdict
from math import isqrt
from digits import require
from words import width,syndrome,fill

def separating_prime(keys, lower):
    p = lower + (1 if lower % 2 == 0 else 2)
    while True:
        if all(p % v for v in range(3,isqrt(p)+1,2)):
            if len({x % p for x in keys}) == len(keys):
                return p
        p += 2

def dimensions(m,K):
    return ((K-1)//m).bit_length()

def neighborhood(old,K,r):
    return sorted({t for z in old for t in range(max(0,z-r),min(K,z+r+1))})

def layout(group,m):
    # Exact keys are bit masks. Center multiplicities give slot order.
    table = {}
    heads = []
    values = []
    for h in sorted(group):
        for turn,nodes in group[h]:
            for slot,mask,count,key in nodes:
                at = len(heads)
                table[h,turn,slot] = mask,at,count
                heads.extend([h]*count)
                values.extend([key]*count)
    require(len(heads) == m)
    return table,heads,values

def candidates(y,table,r,K,lookup):
    mask,_,_ = table[lookup(y)]
    answer = []
    for delta in range(-r,r+1):
        if not (mask >> (delta+r)) & 1:
            continue
        z = y+delta
        require(0 <= z < K)
        _,start,n = table[lookup(z)]
        require(n > 0)
        answer.extend((z,j) for j in range(start,start+n))
    require(answer)
    return answer

def encode(w,old,K,n,r=1):
    m = len(old)
    b = dimensions(m,K)
    count = Counter(old)
    keys = neighborhood(old,K,r)
    one = separating_prime(keys,4*len(keys))
    two = separating_prime([x%one for x in keys],4*len(keys))
    w.natural(one)
    w.natural(two)
    group = defaultdict(list)
    waiting = defaultdict(list)
    for x in keys:
        waiting[x>>b].append(x)
    active = list(range(m))
    turn = 0
    while waiting:
        if turn == 0:
            for h in active:
                w.unary(len(waiting.get(h,[])))
        total = sum(map(len,waiting.values()))
        def attempt():
            for A in range(1,two):
                for B in range(two):
                    all_slots = {}
                    good = 0
                    for h,T in waiting.items():
                        slots = defaultdict(list)
                        for z in T:
                            slot = ((A*(z%one%two)+B)%two) % (4*len(T))
                            slots[slot].append(z)
                        good += sum(len(t) == 1 for t in slots.values())
                        all_slots[h] = slots
                    if good*2 >= total:
                        return A,B,all_slots
            raise ArithmeticError("no good scattering")
        A,B,H = attempt()
        w.put(A-1,two-1)
        w.put(B,two)
        pending = defaultdict(list)
        for h in active:
            if h not in waiting:
                continue
            size = 4*len(waiting[h])
            flags = 0
            nodes = []
            for slot,vals in sorted(H[h].items()):
                if len(vals) > 1:
                    pending[h].extend(vals)
                    continue
                z = vals[0]
                flags |= 1 << slot
                mask = sum(int(count[z+d]>0)<<(r+d) for d in range(-r,r+1))
                nodes.append((slot,mask,count[z],z))
            w.put(flags,1<<size)
            for slot,mask,u,z in nodes:
                w.put(mask-1,(1 << (2*r+1))-1)
                if u:
                    w.unary(u-1)
            group[h].append((turn,nodes))
        active = sorted(pending)
        waiting = pending
        turn += 1
    _,heads,ordered = layout(group,m)
    small = [z-(h<<b) for z,h in zip(ordered,heads)]
    for digit in syndrome(small,b,m-n):
        w.put(digit, 1 << width(m,b))
    return turn

def decode(w,m,K,now,r=1):
    b = dimensions(m,K)
    one = w.next_int(32+3*(m.bit_length()+K.bit_length().bit_length()))
    two = w.next_int(32+3*(m.bit_length()+one.bit_length().bit_length()))
    require(min(one,two) >= 3)
    group = defaultdict(list)
    limit = m*(2*r+1)
    waiting = {h:v for h in range(m) if (v:=w.count(limit)) > 0}
    require(m >= 1 and 1 <= sum(waiting.values()) <= limit)
    rounds = []
    while waiting:
        total = sum(waiting.values())
        turn = len(rounds)
        A = 1+w.get(two-1)
        B = w.get(two)
        rounds.append((A,B,waiting))
        pending = {}
        for h,t in waiting.items():
            flags = w.get(1 << (4*t))
            require(flags.bit_count() <= t)
            if flags.bit_count() < t:
                pending[h] = t-flags.bit_count()
            nodes = []
            while flags:
                slot = (flags & -flags).bit_length()-1
                flags ^= 1 << slot
                mask = 1+w.get((1 << (2*r+1))-1)
                u = 1+w.count(m-1) if (mask>>r)&1 else 0
                nodes.append((slot,mask,u,None))
            group[h].append((turn,nodes))
        require(sum(pending.values())*2 <= total)
        waiting = pending
    table,heads,_ = layout(group,m)
    def lookup(x):
        h = x>>b
        for turn,(A,B,groups) in enumerate(rounds):
            if h not in groups:
                break
            slot = ((A*(x%one%two)+B)%two) % (4*groups[h])
            where = h,turn,slot
            if where in table:
                return where
        raise ValueError("observation outside the retained neighborhood")

    # For equal symmetric radii, the earliest available candidate works.
    # Exchange two chosen copies if the first one took the later position.
    known = [None]*m
    last = -1
    for y in sorted(now):
        require(0 <= y < K)
        options = candidates(y,table,r,K,lookup)
        found = False
        for z,j in options:
            if known[j] is None and z >= last:
                require(z >> b == heads[j])
                known[j] = z-(heads[j]<<b)
                last = z
                found = True
                break
        require(found,"no matching")
    checks = [w.get(1 << width(m,b)) for _ in range(m-len(now))]
    solved = fill(known,b,checks)
    out = sorted((h<<b)+v for h,v in zip(heads,solved))
    require(out[-1] < K)
    return out
