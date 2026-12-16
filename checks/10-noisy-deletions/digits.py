"""Mixed radices and enumerative coding, using nonnegative integers only."""
from math import comb

def require(ok, reason="invalid record"):
    if not ok:
        raise ValueError(reason)

class Digits:
    """Store the first digit at the least significant end.

    The bounds can depend on digits already read. The byte length is checked
    against the product of the radices, including any leading zero bytes.
    """
    def __init__(self, data=b""):
        self.v = int.from_bytes(data, "little")
        self.radix = 1
        self.initial = data

    def put(self, x, base):
        require(type(x) is int and 0 <= x < base, "digit out of range")
        self.v += self.radix * x
        self.radix *= base

    def get(self, base):
        require(base >= 1, "bad radix")
        self.v, digit = divmod(self.v, base)
        self.radix *= base
        return digit

    def bits(self):
        return (self.radix - 1).bit_length()

    def bytes(self):
        return self.v.to_bytes((self.bits()+7)//8, "little")

    def check(self):
        require(self.v == 0 and len(self.initial) == (self.bits()+7)//8, "bad length or padding")

    def unary(self, length):
        require(length >= 0)
        self.put(1 << length, 2 << length)

    def count(self, limit):
        for length in range(limit+1):
            if self.get(2):
                return length
        raise ValueError("bad unary count")

    def natural(self, value):
        # Elias gamma for value + 1
        require(value >= 0)
        length = (value+1).bit_length()-1
        self.unary(length)
        self.put(value+1-(1 << length), 1 << length)

    def next_int(self, max_bits):
        length = self.count(max_bits)
        return self.get(1 << length)+(1 << length)-1

    def subset(self, a, size):
        require(all(0 <= k < size for k in a) and all(u < v for u,v in zip(a,a[1:])))
        self.put(sum(comb(k, j+1) for j,k in enumerate(a)), comb(size,len(a)))

    def pick(self, length, size):
        require(0 <= length <= size)
        v = self.get(comb(size,length))
        ans = []
        for j in range(length,0,-1):
            a, b = j-1, size
            while b > a+1:
                mid = (a+b)//2
                if comb(mid,j) <= v:
                    a = mid
                else:
                    b = mid
            ans.append(a)
            v -= comb(a,j)
            size = a
        require(v == 0)
        return ans[::-1]

    def bag(self, a, size):
        require(size >= 1)
        self.subset([k+i for i,k in enumerate(a)], size+len(a)-1)

    def multiset(self, length, size):
        require(size >= 1)
        return [k-i for i,k in enumerate(self.pick(length, size+length-1))]
