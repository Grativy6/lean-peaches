"""Construct a family with one shared pair of old reports and
(m+2)^(left * right) different one-change clock reports.
"""
from visits import Line,as_logs,answer,changes
from math import comb


class Split:
    def __init__(self,n,m,k=1):
        if m<2 or k<1 or n+1<(k+1)*m+2:
            raise ValueError("need two names, a positive deletion budget and two endpoints")
        self.line=Line(n)
        self.m,self.k=m,k
        number=n+1-(k+1)*m
        self.low=range(number//2)
        self.high=range(number//2+(k+1)*m,n+1)
        self.keys=[(i,j) for i in self.low for j in self.high]
        self.total=(m+2)**len(self.keys)
        self.bits=(self.total-1).bit_length()
        # k+1 disjoint Alice routes and k+1 disjoint routes avoiding Alice.
        start=number//2
        alice=range(start,start+k+1)
        early=range(start+k+1,start+2*(k+1))
        self.cut=early.stop-1
        base={}
        for h in alice:
            for i in self.low:base[i,h]=1
            for j in self.high:base[h,j]=1
        for h in early:
            for i in self.low:base[i,h]=2
            for name in range(2,m):
                base[h,h+k+1]=name
                h+=k+1
            for j in self.high:base[h,j]=m
        # These internal turns cover any crossing on the original clock.
        # They cannot skip a later stage of the second family.
        for block in [alice,early]:
            for i in block:
                for j in block:
                    if i<j:base[i,j]=0
        assert sum(v==0 for v in base.values())==2*comb(k+1,2)>=k+1
        self.base=as_logs(self.line,m,base)

    def word(self,last):
        if not 1<=last<=self.m:raise ValueError("unknown name")
        first=2 if last==1 else 1
        return (first,)*self.cut+(last,)*(self.line.n-self.cut)

    def install(self,digits):
        if len(digits)!=len(self.keys) or any(not 0<=x<=self.m+1 for x in digits):
            raise ValueError("one valid state per crossing")
        data=list(self.base)
        for e,v in zip(self.keys,digits):
            for i in range(1,self.m+1):
                if v==self.m+1 or v==i:data[i-1]|=self.line.bit[e]
        return tuple(data)

    def recover(self,logs,i,j):
        if i not in self.low or j not in self.high:raise ValueError("outside crossing block")
        out=[]
        for s in range(1,self.m+1):
            seq=self.word(s)
            assert changes(seq)==1
            if not answer(self.line,logs,seq,1<<i,shift=(1<<j)-(1<<(i+1))):
                out.append(s)
        if len(out)==self.m:return 0
        if not out:return self.m+1
        if len(out)==1:return out[0]
        raise ValueError("inconsistent with the constructed family")


if __name__=="__main__":
    for m in (2,3,4,5):
        for k in (1,2,3):
            n=m*(k+1)+7
            f=Split(n,m,k)
            for j in range(m+2):
                digits=[(i+j)%(m+2) for i in range(len(f.keys))]
                data=f.install(digits)
                assert [f.recover(data,*e) for e in f.keys]==digits
            print(n,"links",m,"eligible names",k,"ignored, checked every position and symbol")
    f=Split(137,3)
    d=[(i*31+2)%5 for i in range(len(f.keys))]
    logs=f.install(d)
    for i in (0,1,2,3,4,31,97,2000,4355):
        assert f.recover(logs,*f.keys[i])==d[i]
    print("137 links",len(f.keys),"positions",f.bits,"extra bits, nine checks on full logs")
