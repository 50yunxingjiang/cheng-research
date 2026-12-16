"""Constant-factor states for one deletion; exact state count near onset.
The decoder uses a sorted list of the later noisy observations, not the past.
Rational inputs are exact. Record indices count possible messages, not bytes.
"""
from fractions import Fraction as F
from math import ceil

def require(claim):
    if not claim:
        raise ValueError("invalid arguments, record, or side information")

def exact(x):
    require(isinstance(x,(F,int,str)) and not isinstance(x,bool))
    return F(x)

class One:
    def __init__(self,m,B,old,new,rho):
        self.B,self.old,self.new,self.rho = map(exact,(B,old,new,rho))
        require(type(m) is int and m >= 2 and self.B>0 and min(self.old,self.new)>=0 and self.rho>0)
        self.m = m
        self.n = m-1
        self.lam = 2*(self.old+self.new)
        self.eps = self.rho*2
        self.M = max(F(0),self.B-2*self.old)
        self.D = self.n*self.lam
        self.P = self.D+self.eps
        self.A = self.M-self.D
        self.goal = self.rho+min(self.B/2,self.old+self.D/2)
        self.H = (self.n+2)*self.lam
        if self.A <= self.eps:
            self.branch = "constant"
            self.states = 1
        elif self.A <= min(2*self.lam,self.lam+self.eps):
            self.branch = "stairs"
            self.b = ceil(self.A/self.eps)-1
            self.states = m*self.b+1
        elif self.eps >= self.lam:
            self.branch = "total"
            self.states = ceil((self.M+self.D)/self.eps)+2
        else:
            self.branch = "two"
            self.short = ceil((2*self.H+self.lam+self.D)/self.eps)+2
            self.wide = ceil((self.M+self.D)/(self.lam/2))+2
            self.states = self.short+16*self.wide
        self.bits = (self.states-1).bit_length()

    def level(self,x,i):
        return min(self.b,max(0,(x-i*self.lam)//self.eps))

    def encode(self,old):
        require(len(old)==self.m)
        if self.branch == "constant":
            return 0
        x = sorted(min(self.M,max(F(0),exact(v)-self.old)) for v in old)
        if self.branch == "stairs":
            return sum(self.level(v,i) for i,v in enumerate(x))
        if self.branch == "total":
            return sum(x)//self.eps % self.states
        if x[-1]-x[0] <= self.H:
            return sum(x)//self.eps % self.short
        u = self.lam/2
        residue = (x[0]//u)%4 + 4*((x[-1]//u)%4)
        return self.short + 16*((sum(x)//u)%self.wide) + residue

    def inverse(self,side,code,low):
        # Insert a candidate at each position. The other n terms have
        # fixed prefix/suffix sums and only one term needs inversion.
        rest = sum(self.level(x,i+1) for i,x in enumerate(side))
        result = None
        for i in range(self.m):
            l = side[i-1] if i else F(0)
            h = side[i] if i<self.n else self.M
            need = code-rest
            if low:
                if 0 < need <= self.b:
                    l = max(l,i*self.lam+need*self.eps)
                if need <= self.b and l <= h:
                    result = l if result is None else min(result,l)
            else:
                if 0 <= need < self.b:
                    h = min(h,i*self.lam+(need+1)*self.eps)
                # Equality at an open upper endpoint may add just the
                # closure; only a nonempty feasible interval is allowed.
                if need >= 0 and l <= h and self.level(l,i) <= need:
                    result = h if result is None else max(result,h)
            if i < self.n:
                rest += self.level(side[i],i)-self.level(side[i],i+1)
        require(result is not None)
        return result

    @staticmethod
    def unpack(a,b,unit,modulus,tag):
        # At most one integer in this range has this residue.
        t = a//unit
        value = t+(tag-t)%modulus
        require(value <= b//unit < value+modulus)
        return max(a,value*unit), min(b,(value+1)*unit)

    def totals(self,left,right,tag):
        a,c = F(0),self.M
        extreme = None
        if self.branch == "total":
            width,mult = self.eps,self.states
        elif tag < self.short:
            width,mult = self.eps,self.short
            a = max(a,left[0]-self.H)
            c = min(c,right[0]+self.H)
        else:
            width,mult = self.lam/2,self.wide
            tag,extreme = divmod(tag-self.short,16)
        floor_sum,ceil_sum = sum(left),sum(right)
        t0,t1 = self.unpack(a+floor_sum,c+ceil_sum,width,mult,tag)
        lo,hi = max(a,t0-ceil_sum),min(c,t1-floor_sum)
        if extreme is not None:
            # If the lost value could have been the minimum, the maximum
            # must have survived for *every* possible history, and vice versa.
            if lo <= right[-1]-self.H:
                require(hi < left[-1])
                j,r = -1,extreme//4
            else:
                j,r = 0,extreme%4
            l,h = self.unpack(left[j],right[j],width,4,r)
            lo = max(lo,t0-ceil_sum+right[j]-h)
            hi = min(hi,t1-floor_sum+left[j]-l)
        return lo,hi

    def interval(self,tag,new):
        require(type(tag) is int and 0 <= tag < self.states and len(new)==self.n)
        if self.branch == "constant":
            return F(0),self.B
        y = sorted(exact(v)-self.old for v in new)
        left = [max(F(0),v-self.lam/2) for v in y]
        right = [min(self.M,v+self.lam/2) for v in y]
        require(all(a<=b for a,b in zip(left,right)))
        if self.branch == "stairs":
            lo = self.inverse(right,tag,True)
            hi = self.inverse(left,tag,False)
        else:
            lo,hi = self.totals(left,right,tag)
        require(0 <= lo <= hi <= self.M and hi-lo <= self.P)
        return lo,hi+2*self.old

    def recover(self,tag,new):
        a,b = self.interval(tag,new)
        return (a+b)/2

if __name__ == "__main__":
    for B in ("8.5","8.500001","9","9.5"):
        q = One(5,B,0,1,"0.25")
        print(B,q.states,q.bits)
