"""One deletion. A sorted residue formula and an independent decision scan."""
from fractions import Fraction as F
from math import ceil

def require(z):
    if not z:
        raise ValueError("domain")

def exact(x):
    require(not isinstance(x,bool) and isinstance(x,(int,str,F)))
    return F(x)

class Relay:
    def __init__(self,m,B,old,new,rho):
        require(type(m) is int and m>=2)
        self.B,self.old,self.new,self.rho = map(exact,(B,old,new,rho))
        require(self.B>0 and min(self.old,self.new)>=0 and self.rho>0)
        self.m = m
        self.lam = 2*(self.old+self.new)
        self.eps = 2*self.rho
        self.D = (m-1)*self.lam
        self.M = max(0,self.B-2*self.old)
        self.H = m*self.lam+self.eps
        self.A = self.M-self.D
        self.b = max(0,ceil(self.A/self.eps)-1)
        self.P = self.D+self.eps
        self.limit = m*self.b
        self.states = self.limit+1
        self.proved_exact = not self.limit or self.limit*self.eps < self.A+2*self.D
        self.bytes = (self.limit.bit_length()+7)//8
        self.goal = min(self.B/2,self.old+self.P/2)

    def unit(self,x,t):
        return max(0,ceil((x+t*self.lam)/self.H)-1)

    def clipped(self,x):
        require(len(x) == self.m)
        return [min(self.M,max(F(0),exact(u)-self.old)) for u in x]

    def index(self,x):
        if self.limit == 0:
            return 0
        if not self.lam:
            return sum(self.unit(t,0) for t in self.clipped(x))
        pieces = [divmod(u,self.H) for u in self.clipped(x)]
        Q = sum(u[0] for u in pieces)
        z = sorted(u[1] for u in pieces)
        best = 0
        for r in range(self.m):
            level,i = divmod(Q-r,self.m)
            s = ceil((z[i]+level*self.H+r*self.lam)/self.eps)-1
            s = min(self.b-int(r>0),s)
            if s>=0:
                best = max(best,self.m*s+r)
        return best

    def slow(self,old):
        x = self.clipped(old)
        best = 0
        for r in range(self.m):
            a,b = -1,(self.limit-r)//self.m+1
            while a+1 < b:
                mid = (a+b)//2
                t = mid*self.m+r
                if sum(self.unit(v,t) for v in x) >= t:
                    a = mid
                else:
                    b = mid
            if a>=0:
                best = max(best,a*self.m+r)
        return best

    def encode(self,x):
        require(len(x)==self.m)
        return self.index(x).to_bytes(self.bytes,"little")

    def boundary(self,x,c):
        answer = self.M
        for t in range(c,min(c+self.m,self.limit+1)):
            target = t-sum(self.unit(v,t) for v in x)
            if target <= 0:
                return F(0)
            answer = min(answer,target*self.H-t*self.lam)
        return max(F(0),answer)

    def interval(self,data,now):
        require(type(data) is bytes and len(data)==self.bytes and len(now)==self.m-1)
        c = int.from_bytes(data,"little")
        require(c <= self.limit)
        if self.limit == 0:
            return F(0),self.B
        y = [exact(z)-self.old for z in now]
        left = [max(0,v-self.lam/2) for v in y]
        right = [min(self.M,v+self.lam/2) for v in y]
        require(all(a<=b for a,b in zip(left,right)))
        a = self.boundary(right,c)
        b = self.boundary(left,c+1)
        require(0 <= a <= b <= self.M and b-a <= self.P)
        return a,b+2*self.old

    def recover(self,data,new):
        a,b = self.interval(data,new)
        return (a+b)/2

    def clique(self):
        require(self.proved_exact and self.b>0)
        upper = min(self.A/self.b,(self.A+2*self.D)/self.limit)
        h = (self.eps+upper)/2
        g = max(0,self.b*h-2*self.lam)
        def delta(t):
            a,r = divmod(t,self.m)
            return a*h+r*g
        for t in range(1+self.limit):
            yield [self.old+i*self.lam+delta(t+i) for i in range(self.m)]
