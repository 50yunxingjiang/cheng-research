"""Reference word-erasure code using binary extension fields.

This implementation searches irreducible polynomials in a fixed order. The
complexity theorem uses a deterministic polynomial-time field construction.
If the requested words are shorter than ceil(log2 m) the reference writer
can either pad or store the list. It does not build algebraic geometry codes.
"""
from functools import lru_cache
from digits import require

def remainder(x,y):
    require(y != 0)
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length()-y.bit_length())
    return x

def gcd(x,y):
    while y:
        x,y = y,remainder(x,y)
    return x

def multiply(x,y,p):
    d = p.bit_length()-1
    value = 0
    while y:
        if y & 1:
            value ^= x
        y >>= 1
        x <<= 1
        if x >> d:
            x ^= p
    return value

def inverse(x,p):
    require(x != 0)
    y, a, b = p,1,0
    while x != 1:
        require(x != 0)
        diff = x.bit_length()-y.bit_length()
        if diff < 0:
            x,y,a,b,diff = y,x,b,a,-diff
        x ^= y << diff
        a ^= b << diff
    return remainder(a,p)

def irreducible(p):
    require(p >= 3)
    d = p.bit_length()-1
    x = remainder(2,p)
    y = x
    for i in range(1,d+1):
        y = multiply(y,y,p)
        if 2*i <= d and gcd(p,x ^ y) != 1:
            return False
    return y == x

@lru_cache(maxsize=48)
def field(d):
    require(d > 0)
    for p in range((1 << d)+1, 1 << (d+1), 2):
        if irreducible(p):
            return p
    raise ArithmeticError("missing field")

def solve(columns,rhs,p):
    k = len(rhs)
    require(len(columns) == k and all(len(c) == k for c in columns))
    rows = [list(z)+[r] for z,r in zip(zip(*columns),rhs)]
    for i in range(k):
        j = next((j for j in range(i,k) if rows[j][i]),None)
        require(j is not None, "singular")
        rows[i],rows[j] = rows[j],rows[i]
        inv = inverse(rows[i][i],p)
        rows[i] = [multiply(v,inv,p) for v in rows[i]]
        for j in range(k):
            if j == i or not rows[j][i]:
                continue
            u = rows[j][i]
            for t in range(i,k+1):
                rows[j][t] ^= multiply(u,rows[i][t],p)
    return [row[-1] for row in rows]

def column(i,k,p):
    out = [1]
    for _ in range(1,k):
        out.append(multiply(i,out[-1],p))
    return out

def width(m,b):
    return max(b,(m-1).bit_length())

def syndrome(values,b,k):
    m = len(values)
    p = field(width(m,b))
    ans = [0]*k
    for i,z in enumerate(values):
        if z is None:
            continue
        require(0 <= z < 1 << b)
        for j,v in enumerate(column(i,k,p)):
            ans[j] ^= multiply(z,v,p)
    return ans

def fill(values,b,checks):
    missing = [i for i,v in enumerate(values) if v is None]
    k = len(missing)
    require(k == len(checks) and k >= 1, "erasure count")
    p = field(width(len(values),b))
    rhs = [x ^ y for x,y in zip(checks,syndrome(values,b,k))]
    out = list(values)
    for i,x in zip(missing,solve([column(i,k,p) for i in missing],rhs,p)):
        require(x < (1 << b))
        out[i] = x
    return out
