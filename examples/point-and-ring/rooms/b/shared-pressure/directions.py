"""Exact one-edge deletion controls. Builds one solution operator per tree.
The two test directions here are finite rational Gaussian mixtures.
"""
from fractions import Fraction as Q
from math import prod,isqrt
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,require

A,B=Q(5,4),Q(2)
times=[Q(0),Q(1),Q(3),A,1+2*A,B,1+2*B]
paths=[["p0","p1"],["toA","pA","fromA"],["toB","pB","fromB"]]
edges={"p0":(0,1),"p1":(1,2),"pA":(3,4),"pB":(5,6),
       "toA":(0,3),"fromA":(2,4),"toB":(0,5),"fromB":(2,6)}


def neutral(n,scale):
    widths=[Q(i*n) for i in range(1,9)]
    return [(x,scale*prod(-x-2*t for t in times)/prod(y-x for y in widths if y!=x))
            for x in widths]


def primitive(f,t):
    return sum(c/(2*(x+2*t)) for x,c in f)


def pressure(f,t):
    return sum(c*d/(2*(x+2*t)*(y+2*t)*(x+y+4*t)) for x,c in f for y,d in f)


def cost(t):
    return 2*(1+t)**2


def branches(f):
    a,b,c,d=(cost(t)*pressure(f,t) for t in [0,1,A,B])
    return a+b,c,d


def slope(f):
    # Derivative of signed speed at ordinary radius 2, time 3.
    return sum(I(c*(a-2)/(a+6)**3)*exp(I(-4)/(I(a)+6)) for a,c in f)


def lift(values):
    # The seven correcting widths are 1 through 7.
    widths=list(map(Q,range(1,8)))
    def num(x):
        return sum(2*v*prod(w+2*t for w in widths)*
                   prod((x-2*s)/(2*t-2*s) for s in times if s!=t)
                   for t,v in zip(times,values))
    return [(x,num(-x)/prod(y-x for y in widths if y!=x)) for x in widths]


def column(tree,name):
    levels={0:Q(0)}
    for _ in range(len(times)):
        for edge in tree:
            i,j=edges[edge]
            step=Q(int(name==edge))
            if i in levels:
                levels[j]=levels[i]+step
            if j in levels:
                levels[i]=levels[j]-step
    assert len(levels)==7
    f=lift([levels[i] for i in range(7)])
    for e in tree:
        i,j=edges[e]
        assert primitive(f,times[j])-primitive(f,times[i])==(1 if e==name else 0)
    return f


def trees():
    for lost in edges:
        pair=[i for i,p in enumerate(paths) if lost not in p]
        close=next(k for k in paths[pair[0]] if k.startswith("p"))
        tree=sorted(set(edges)-{lost,close})
        assert len(tree)==6
        yield lost,pair,close,tree


def check():
    seeds=[neutral(1,10),neutral(100,160000)]
    for f in seeds:
        assert all(primitive(f,t)==0 for t in times)
        require(slope(f)>I("9e-12"),"positive slope")
        assert 0<pressure(f,0)<1
        print("first width",f[0][0],"pressure",I(pressure(f,0)).show(9),
              "derivative",slope(f).show(16))
        print("three weighted charges",*(I(x).show(9) for x in branches(f)))
    x,y=map(branches,seeds)
    for lost,(a,b),close,tree in trees():
        assert x[a]-x[b]>Q(".004") and y[a]-y[b]<Q("-.06")
        size=Q(0)
        for k in tree:
            if k.startswith("p"):
                D=pressure(column(tree,k),0)
                size+=cost(times[edges[k][0]])*(1+isqrt(D.numerator//D.denominator))
        print("withdraw",lost,"closing",close,"contrast",a,b,"operator upper",size)
        assert size<10**6


if __name__=="__main__":
    check()
