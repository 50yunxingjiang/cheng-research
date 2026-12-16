"""Independent collision certificate via 3+2 Laplace expansion of six minors."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import json
from pathlib import Path
from itertools import combinations, product
import numpy as np

P = 469762049
assert __debug__ and 10 * (P - 1)**2 < 2**63

def directions(q):
    w, *v = q
    v = np.array(v, dtype=np.int64)
    x = np.array(list(product([1], [1,-1], [1,-1])), dtype=np.int64)
    # Quaternion conjugation without the common denominator
    return (w*w - v @ v)*x + 2*(x @ v)[:,None]*v + 2*w*np.cross(v,x)

def block(frames, first):
    choices = []
    for i, q in enumerate(frames):
        d = directions(q)
        signs = [1] if first and i == 0 else [-1,1]
        choices.append([(a,b,s) for a,b,s in product(d,d,signs)])
    rows = []
    counts = []
    for seq in product(*choices):
        rows.append([np.concatenate((a,s*b)) for a,b,s in seq])
        counts.append([sum(np.array_equal(a,t*s*b) for a,b,s in seq) for t in (1,-1)])
    z = np.array(rows).transpose(1,2,0)
    assert np.abs(z).max() < 100000
    return z, np.array(counts)

def main():
    frames = json.loads(Path(__file__).with_name("fixed.json").read_text())["quaternions"]
    (a,b,c), left = block(frames[:3], True)
    (d,e), right = block(frames[3:], False)
    assert left.shape == (16384,2) and right.shape == (1024,2)
    def minor(i,j,k):
        return (a[i]*(b[j]*c[k]-b[k]*c[j]) + a[j]*(b[k]*c[i]-b[i]*c[k])
                + a[k]*(b[i]*c[j]-b[j]*c[i])) % P
    terms = []
    for omit in range(6):
        cols = [i for i in range(6) if i != omit]
        u,v = [],[]
        for r,s in combinations(range(5),2):
            i,j = cols[r],cols[s]
            u.append(minor(*(k for k in cols if k not in (i,j))))
            v.append(((-1)**(omit+r+s+1)*(d[i]*e[j]-d[j]*e[i])) % P)
        terms.append((np.stack(u,axis=1).copy(), np.stack(v)))
    zeros = total = 0
    for start in range(0,len(left),256):
        sl = slice(start,start+256)
        pure = np.any(left[sl,None,:]+right[None,:,:] >= 3,axis=2)
        # Signed maximal minors span the kernel when nonzero.
        # A pair of unit inputs requires equal squared norms in both halves.
        gap = 0
        for i,(u,v) in enumerate(terms):
            h = (u[sl] @ v) % P
            gap = gap + (1 if i<3 else -1)*h*h
        assert np.array_equal(gap % P == 0,pure)
        total += pure.size
        zeros += int(pure.sum())
    return dict(modulus=P, normalized_choices=total, single_side=zeros,
                unequal_squared_norms=total-zeros, unresolved=0)

if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
