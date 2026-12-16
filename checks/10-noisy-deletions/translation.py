"""Remove one absolute coordinate. No prime, shared seed or color table."""
from digits import require

def differences(gaps,r):
    return sorted({abs(g-h+e) for g in gaps for h in gaps
                   for e in range(-2*r,2*r+1) if g-h+e})

def bad_mass(x, denom, radius):
    # Total length in [0,x) within radius of a multiple of denom.
    q,w = divmod(x, denom)
    return 2*q*radius + min(w,radius) + max(0,w-denom+radius)

def params(gaps, r):
    from math import lcm
    require(gaps and gaps[0] == 0 and r >= 0)
    S = differences(gaps,r)
    if not S:
        return 0, 1, 1
    C = len(S)
    # An integral common denominator avoids any floating point tie decision.
    z = lcm(*S)
    weights = [z//u for u in S]
    a,den = 0,1
    while den <= 16*C*S[-1]:
        den *= 2
        a *= 2
        delta = 0
        for u,w in zip(S,weights):
            p = 4*C*u
            d = den*4*C
            b = p*a
            delta += w*(2*bad_mass(b+p,d,den)-bad_mass(b,d,den)-bad_mass(b+2*p,d,den))
        if delta > 0:
            a += 1
    num,den = 2*a+1,2*den
    count = 8*C
    for u in S:
        rem = u*num % den
        require(min(rem,den-rem)*count >= den, "bad separating angle")
    return num,den,count

def label(x,c):
    num,den,count = c
    return ((num*x) % den)*count//den

def write(w,old,K,r):
    gaps = [z-old[0] for z in old]
    w.bag(gaps[1:],K)
    c = params(gaps,r)
    w.put(label(old[0],c),c[2])

def read(w,m,K,y,r):
    gaps = [0] + w.multiset(m-1,K)
    c = params(gaps,r)
    wanted = w.get(c[2])
    ok = {y-h+e for h in gaps for e in range(-r,r+1)
          if 0 <= y-h+e <= K-1-gaps[-1] and label(y-h+e,c) == wanted}
    require(len(ok) == 1, "no common origin")
    a = ok.pop()
    return [a+i for i in gaps]
