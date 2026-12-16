"""Exact near-onset coding for k deleted items. Standard library only."""
from fractions import Fraction as F
from math import ceil

def exact(x):
    if isinstance(x,bool) or not isinstance(x,(F,int,str)):
        raise TypeError("exact rational required")
    return F(x)

def require(ok):
    if not ok:
        raise ValueError("parameters, record, or observations")

def clip(z,l,r):
    return min(r,max(l,z))

class Steps:
    """Applicable when B-2 eta <= 2(n+1)(eta+delta)+2 rho.

    If A <= eps the empty word suffices. If A > eps, optimality is
    established for b eps < lam. The algorithm can work beyond this
    range; the number of colors then need not be optimal.
    """
    def __init__(self,m,k,B,old,new,rho):
        self.B,self.old,self.new,self.rho = map(exact,(B,old,new,rho))
        require(type(m) is int and type(k) is int and 1 <= k < m)
        require(self.B > 0 and self.old >= 0 and self.new >= 0 and self.rho > 0)
        self.m,self.k,self.n = m,k,m-k
        self.lam,self.eps = 2*(self.old+self.new),2*self.rho
        self.M = max(0,self.B-2*self.old)
        self.D = self.n*self.lam
        self.P = self.D+self.eps
        self.A = self.M-self.D
        self.w = self.A-self.eps
        require(self.w <= self.lam)
        self.b = max(0,ceil(self.A/self.eps)-1)
        self.t = self.b*self.eps
        self.proved_exact = not self.b or self.t < self.lam
        self.stride = (self.n+1)*self.b
        self.states = 1+self.k*self.stride
        self.bits = (self.states-1).bit_length()
        self.size = (self.bits+7)//8
        self.goal = min(self.B/2,self.old+self.P/2)

    def term(self,z,i):
        return clip((z-i*self.lam)//self.eps,0,self.b)

    def index(self,old):
        require(len(old)==self.m)
        if self.b == 0:
            return 0
        x = sorted(clip(exact(v)-self.old,0,self.M) for v in old)
        L = min(self.k,sum(v < self.t for v in x))
        if L == 0:
            return 0
        start = 1+(L-1)*self.stride
        total = self.term(x[L-1],0)
        for i in range(1,self.n+1):
            z = x[L+i-1]
            if z >= i*self.lam+self.t:
                return start+i-1
            total += self.term(z,i)
        require(self.n+total < self.stride)
        return start+self.n+total

    def encode(self,old):
        return self.index(old).to_bytes(self.size,"little")

    def interval(self,data,new):
        require(type(data) is bytes and len(data)==self.size and len(new)==self.n)
        code = int.from_bytes(data,"little")
        require(code < self.states)
        if self.b == 0:
            return [(F(0),self.B)]*self.k
        if code == 0:
            cut = [self.w]*self.k
        else:
            L0,offset = divmod(code-1,self.stride)
            L = L0+1
            y = sorted(exact(z)-self.old for z in new)
            if offset < self.n:
                threshold = offset*self.lam+self.t+self.lam/2
                j = L+offset-sum(z < threshold for z in y)
                require(0 <= j <= self.k)
                cut = [F(0)]*j+[self.w]*(self.k-j)
            else:
                known = sum(self.term(min(self.M,z+self.lam/2),i+1)
                            for i,z in enumerate(y))
                middle = clip((offset-self.n-known)*self.eps,F(0),self.w)
                cut = [F(0)]*L0+[middle]+[self.w]*(self.k-L)
        return [(x,x+self.P+2*self.old) for x in cut]

    def recover(self,data,new):
        return [(a+b)/2 for a,b in self.interval(data,new)]

if __name__ == "__main__":
    for B in ("6.25","6.250001","6.5","6.500001","7.2"):
        problem = Steps(6,3,B,0,1,"0.125")
        print(B,problem.states,problem.bits,problem.proved_exact)
