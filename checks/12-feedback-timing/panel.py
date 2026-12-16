"""Integer check of a fixed five-frame menu in R^3. Python 3.10+ and NumPy.
All scalar projections may use different unknown cube diagonals at every step.
"""
from itertools import combinations, product
import numpy as np
import json,math
FRAMES=((1,0,0,0),(1,1,3,4),(25,63,12,73),(97,32,14,1),(73,13,55,11))
MOD=536870909
LABELS=tuple((1,a,b)for a,b in product((-1,1),repeat=2))
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def alt(a,b,k=1):return tuple(u+k*v for u,v in zip(a,b))
def cross(a,b):return tuple(a[i-2]*b[i-1]-b[i-2]*a[i-1] for i in range(3))
def norm(a):return dot(a,a)
def det(v):return dot(cross(v[0],v[1]),v[2])
def cell(x):return tuple((i//math.gcd(*x))*(1 if next(j for j in x if j)>0 else -1)for i in x)
def rot(q):
    w,x,y,z=q;d=norm(q)
    v=((d-2*y*y-2*z*z,2*x*y-2*w*z,2*x*z+2*w*y),
       (2*x*y+2*w*z,d-2*x*x-2*z*z,2*y*z-2*w*x),
       (2*x*z-2*w*y,2*y*z+2*w*x,d-2*x*x-2*y*y))
    assert det(v)==d**3 and all(dot(a,b)==(i==j)*d*d for i,a in enumerate(v)for j,b in enumerate(v))
    return [tuple(dot(a,l)for a in v)for l in LABELS]
def lines(r):
    return sorted(set(cell(x) for x in list(r)+[alt(a,b,t)for a,b in combinations(r,2)for t in (-1,1)]))
def local(R):
    v=list(map(lines,R))
    d=[abs(det(rows))for triple in combinations(v,3)for rows in product(*triple)]
    assert min(d)>0
    bounds=[]
    for i,j in combinations(range(5),2):
        for k,l in combinations([z for z in range(5)if z not in (i,j)],2):
            for a,b in product(v[i],v[j]):
                z=cross(a,b)
                for c,e in product(R[k],R[l]):bounds.append(abs(det((z,c,e))))
    assert min(bounds)>0
    pts=0
    for i,j in [(0,1),(1,0)]:
        for a,b in product(R[i],R[j]):
            w=dot(a,b)
            assert w and norm(cross(a,b))
            y=alt(tuple(norm(a)*u for u in b),a,-w)
            assert dot(a,y)==0
            assert all(dot(h,y) for h in R[i]if h!=a)
            assert all(abs(dot(h,y))!=abs(dot(b,y)) for h in R[j]if h!=b)
            pts+=1
    return dict(bad_directions=[len(b)for b in v],triple_checks=len(d),boundary_checks=len(bounds),
                smallest_abs_det=min(d),smallest_abs_boundary_det=min(bounds),special_tests=pts)

def scalar_det(M):
    # Fraction-free elimination, including row pivots. Only used when
    # modular arithmetic did not decide a determinant and on audit samples.
    M=[list(map(int,row)) for row in M]
    den=1;sg=1;n=len(M)
    for j in range(n-1):
        k=next((k for k in range(j,n)if M[k][j]),None)
        if k is None:return 0
        if k!=j:M[j],M[k]=M[k],M[j];sg=-sg
        for u in range(j+1,n):
            for v in range(j+1,n):
                num=M[u][v]*M[j][j]-M[u][j]*M[j][v]
                assert num%den==0
                M[u][v]=num//den
        den=M[j][j]
    return sg*M[-1][-1]
def panel(R):
    # Every row comes from a pair of diagonals and a relative sign.  Reverse
    # all second signs together to set the first sign positive.
    rows=[];same=[];neg=[]
    for i,V in enumerate(R):
        cells=[(a,b,s)for a,b,s in product(range(4),range(4),(1,)if i==0 else (1,-1))]
        rows.append(np.array([V[a]+tuple(s*x for x in V[b])for a,b,s in cells],dtype=np.int64))
        same.append(np.array([int(a==b and s>0)for a,b,s in cells]))
        neg.append(np.array([int(a==b and s<0)for a,b,s in cells]))
    gram={}
    for i,j in combinations(range(5),2):
        gram[i,j]=rows[i][:,:3]@rows[j][:,:3].T-rows[i][:,3:]@rows[j][:,3:].T
    assert all(max(abs(int(x.min())),abs(int(x.max())))<2**43 for x in gram.values())
    n=ok=trivial=extra=compared=0;bad=[]
    for start in range(0,16*32**3,8192):
        labels=np.arange(start,start+8192,dtype=np.int64)[:,None]
        idx=[labels//32**3,(labels//1024)%32,(labels//32)%32,labels%32,np.arange(32,dtype=np.int64)[None,:]]
        simple=(sum(c[q]for c,q in zip(same,idx))>=3)|(sum(c[q]for c,q in zip(neg,idx))>=3)
        trivial+=int(simple.sum());n+=simple.size
        aa,bb,cc,dd,ee,ff=[gram[i,j][idx[i],idx[j]]%MOD for i,j in combinations(range(4),2)]
        u,v,w,z=[gram[i,4][idx[i],idx[4]]%MOD for i in range(4)]
        # If A is the hollow four-by-four leading block, the full
        # determinant is -x^T adj(A) x. Evaluate half its negative.
        r=aa*ff%MOD;s=bb*ee%MOD;t=cc*dd%MOD
        part=(r-s-t)%MOD;other=(s-r-t)%MOD;last=(t-r-s)%MOD
        diag=[dd*ee%MOD*ff%MOD,bb*cc%MOD*ff%MOD,aa*cc%MOD*ee%MOD,aa*bb%MOD*dd%MOD]
        M=sum(h*(q*q%MOD)for h,q in zip(diag,(u,v,w,z)))
        M+=part*((ff*(u*v%MOD)+aa*(w*z%MOD))%MOD)
        M+=other*((ee*(u*w%MOD)+bb*(v*z%MOD))%MOD)
        M+=last*((dd*(u*z%MOD)+cc*(v*w%MOD))%MOD)
        # At most seven products below MOD^2; no signed 64-bit overflow.
        M=M%MOD
        assert not np.any(M[simple])
        left=np.argwhere(~simple & (M==0))
        ok+=int(np.count_nonzero(M))
        def getmat(i,j):
            indices=[int(x[i,0])for x in idx[:4]]+[int(j)]
            small=[[0]*5 for _ in range(5)]
            for x,y in combinations(range(5),2):
                small[x][y]=small[y][x]=int(gram[x,y][indices[x],indices[y]])
            return small,indices
        for i,j in left:
            small,num=getmat(i,j);extra+=1
            if not scalar_det(small):bad.append(num)
        for i in range(0,8192,241):
            j=(i//241+start//8192)%32
            small,_=getmat(i,j)
            assert scalar_det(small)%MOD==(-2*int(M[i,j]))%MOD
            compared+=1
    assert n==ok+extra+trivial==16*32**4
    if bad:raise AssertionError((len(bad),bad[:3]))
    return dict(normalized_choices=n,unreduced_choices=2*n,single_side=trivial,
        modular=ok,integer_remaining=extra,modulus=MOD,scalar_crosschecks=compared)
def main():
    R=list(map(rot,FRAMES))
    return dict(quaternions=FRAMES,local=local(R),global_test=panel(R))
if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),indent=2))
