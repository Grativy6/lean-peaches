"""Explicit families sharing all constant-exclusion reports.
Vertices are ticks 0,...,N-1. All arrows here run in increasing order.
A symbol is absent (0), a sole contributor (1..m), or permanent (m+1).
"""
from math import prod


class Family:
    def __init__(self,m,k):
        assert m>=2 and k>=0
        self.m,self.g=m,k+1
        self.N=0
        self.fixed={}
        self.slots={}
        self.end={}
        self.active=tuple(range(1,m+1))
        self.exit=set()

    def span(self,h):
        assert h>=1
        self.N+=h
        return range(self.N-h,self.N)

    def place(self,i,j,v):
        assert 0<=i<j<self.N and (i,j) not in self.fixed and (i,j) not in self.slots
        if type(v)==int:self.fixed[i,j]=v
        else:self.slots[i,j]=tuple(v)

    def levels(self):
        return prod(len(v) for v in self.slots.values())

    def load(self,offset):
        assert 0<=offset<self.levels()
        result=self.fixed.copy()
        for e,values in self.slots.items():
            offset,pos=divmod(offset,len(values))
            result[e]=values[pos]
        assert not offset
        return result

    def rank(self,digits):
        index=0
        for e,values in reversed(self.slots.items()):
            index=index*len(values)+values.index(digits[e])
        return index

    def suffix(self,groups,r,thin):
        # B entry followed by one leg for each of 2..m. Stages after
        # the first one are shared. Within each route, lane number is fixed.
        self.cut=self.N-1
        stages=[self.span(self.g) for _ in range(self.m-2)]
        right=self.span(r)
        self.exit=set(right)
        for base,A,B in groups:
            for i in base:
                self.end[i]=B.stop-1
                for j in A:self.place(i,j,1)
                for j in B:self.place(i,j,2)
                for j in right:
                    vals=range(self.m+2)
                    if i in thin:
                        # Only the tests for final choices 2..m are needed.
                        assert self.m>=3
                        vals=[0,*range(2,self.m+2)]
                    self.place(i,j,vals)
            for h in A:
                for j in right:self.place(h,j,1)
            for lane,i in enumerate(B):
                for name,row in enumerate(stages,2):
                    e=i,row[lane]
                    if e not in self.fixed:self.place(*e,name)
                    i=row[lane]
                for j in right:
                    if (i,j) not in self.fixed:self.place(i,j,self.m)
        assert all(w in self.fixed.values() for w in self.active)

    def questions(self,edge,log):
        i,j=edge
        if self.arbitrary:
            # Kill every other initial leg from i. Missing legs can repeat
            # the previous choice. Only a change in a nonzero symbol costs.
            for final in self.active:
                names=[final]*(self.N-1)
                prior=None
                for u in range(i+1,j):
                    if u in self.exit:break  # No edge leaves any exit.
                    val=log.get((i,u),0)
                    if val:
                        assert val<=self.m
                        if prior is None:names[:u]=[val]*u
                        names[u-1]=prior=val
                    elif prior is not None:names[u-1]=prior
                yield final,tuple(names)
            return
        if j not in self.exit:
            yield 2,(1,)*(j-1)+(2,)*(self.N-j)
            return
        for final in self.active:
            if final==1 and 1 not in self.slots[edge]:continue
            e=self.end[i] if final==1 else self.cut
            yield final,(2 if final==1 else 1,)*e+(final,)*(self.N-1-e)

    def read(self,edge,log,probe):
        answers=list((last,probe(*edge,s)) for last,s in self.questions(edge,log))
        good=[w for w in self.slots[edge]
              if all(live==bool(w and w!=h) for h,live in answers)]
        assert len(good)==1,(edge,answers,good)
        return good[0]


def blocks(m,k,widths,r,arbitrary=False):
    """Inter-block entries can be binary or arbitrary sole names plus zero."""
    f=Family(m,k)
    f.arbitrary=arbitrary
    groups=[]
    for w in widths:
        L,B,A=f.span(w),f.span(f.g),f.span(f.g)
        for earlier,gates,other in groups:
            for h in gates:
                for j in L:f.place(h,j,1)
            if arbitrary:
                for h in other:
                    for j in L:f.place(h,j,2)
            for i in earlier:
                for j in L:f.place(i,j,range(m+1) if arbitrary else [0,1])
        groups.append((L,A,B))
    f.suffix(groups,r,set())
    return f


def compact(m,k,u,t,r):
    """A run of u ordered ticks followed by t peers, then mg hubs and r exits."""
    f=Family(m,k)
    f.arbitrary=False
    assert m>=3 and u>=f.g
    front,peers=f.span(u),f.span(t)
    L=range(u+t)
    for i in front:
        for j in range(i+1,u):
            f.place(i,j,1 if j-i<=f.g else (0,1))
        for j in peers:
            f.place(i,j,1 if u-i<=f.g else (0,1))
    B,A=f.span(f.g),f.span(f.g)
    f.suffix([(L,A,B)],r,set(front))
    return f


def best_compact(m,k,N):
    # Exact integers. Maximization within this family alone.
    g=k+1
    best=(0,)
    for u in range(g,N-m*g-1):
        for t in range(1,N-m*g-u):
            r=N-m*g-u-t
            binary=(u-g)*(u-g-1)//2+(u-g)*t
            cases=2**binary*(m+1)**(u*r)*(m+2)**(t*r)
            best=max(best,(cases,u,t,r,binary))
    return best
