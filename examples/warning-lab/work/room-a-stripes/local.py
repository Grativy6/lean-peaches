"""Read the local degree on a binary disk via the Lagrange interpolation weights.
Python integers. A cutoff failure is a failure, never a partial root count.
"""
from math import comb

def valuation(x):
    if not x:
        raise ValueError("zero")
    return (abs(x)&-abs(x)).bit_length()-1


class Census:
    def __init__(self,k,precision=72):
        if k<1 or precision<2:
            raise ValueError("positive k and at least two bits required")
        self.k=k
        self.precision=precision
        self.mod=1<<precision
        self.weight=[(-2)**j*comb(k,j) for j in range(min(k+1,precision))]
        self.cost=[valuation(t) for t in self.weight]
        self.nodes=0
        self.losses=[]
        self.top=0
        self.widest=0

    def degree(self,a,d):
        H=1<<d
        n=max(0,1+(self.k-a)//H)
        m=self.precision
        best=self.cost[a] if a<len(self.cost) else m
        best=min(best,m)
        L=0
        tails=[]
        for j,price in enumerate(self.cost):
            if j>=best or j==a:continue
            delta=a-j
            h=d-valuation(delta)
            if h<=0 or price+h>best:continue
            unit=delta>>(d-h)
            factor=pow(unit,-1,self.mod)<<h
            tails.append((price,h,self.weight[j],factor))
        level=1
        while tails and level<=best:
            c=0
            later=[]
            for price,h,t,factor in tails:
                z=t*factor%self.mod
                c+=z
                if price+(level+1)*h<=best:
                    later.append((price,h,z,factor))
            c%=self.mod
            if c and valuation(c)<=best:
                best=valuation(c)
                L=level
            tails=later
            level+=1
        if best>=m:
            raise ArithmeticError(('precision',self.k,a,d))
        self.top=max(self.top,best)
        self.widest=max(self.widest,L)
        return n-1+L,best,L

    def count(self):
        def visit(a,d,data):
            self.nodes+=1
            deg,mu,L=data
            if deg<0:raise ArithmeticError(('degree',self.k,a,d,data))
            if deg<=1:return deg
            if d>=120:raise ArithmeticError(('depth',self.k,a,d))
            x=self.degree(a,d+1)
            y=self.degree(a+(1<<d),d+1)
            lost=deg-x[0]-y[0]
            if lost<0:raise ArithmeticError(('split',self.k,a,d,data,x,y))
            if lost:self.losses.append((a,d,data,x,y,lost))
            return visit(a,d+1,x)+visit(a+(1<<d),d+1,y)
        return visit(0,0,self.degree(0,0))


if __name__=='__main__':
    import sys
    for k in map(int,sys.argv[1:]):
        c=Census(k)
        print(k,c.count(),c.nodes,c.top,c.widest,c.losses)
