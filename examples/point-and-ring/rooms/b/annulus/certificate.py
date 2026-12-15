"""A rational test function and two certified work bounds.
Run with python3 -B certificate.py. No optimization library is needed.
"""
from fractions import Fraction as Q
from itertools import pairwise
from math import factorial
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,pi,require

a=Q(39,20)**2
b=Q(41,20)**2
knots=list(map(Q,[0,1,2,3,'3.5','3.7',a,b,'4.3','4.5',5,6,8,11,16,24]))
rates=list(map(Q,['0.4','1.5',5,20,120,1000]))
# At each knot the value is this integer divided by ten million.
table=[
 [116524,79043,59840,28721,10864,3751,0,0,12361,35402,81803,139030,172611,152550,80284,0],
 [8104591,5334753,2963495,1153410,408330,134491,0,0,21151,55394,97059,80646,-40295,-182992,-170455,0],
 [693619,46022,102501,47226,10607,4184,0,0,-7089,-21307,-45396,-79206,-143554,-26539,71539,0],
 [333758,-61914,-222402,149745,121213,44001,0,0,31755,79871,94751,-36453,-2020,17222,-13840,0],
 [-47600,17794,23998,-97748,118315,84794,0,0,44807,58187,-48600,-4717,3537,-2455,1604,0],
 [4095,-1662,-1677,9259,-44357,72550,0,0,38739,-25722,3499,749,-365,212,-131,0]]
eff=Q(9,10)


def product(x,y):
    z=[Q(0)]*(len(x)+len(y)-1)
    for i,xi in enumerate(x):
        for j,yj in enumerate(y):
            z[i+j]+=xi*yj
    return z


def integrate(p,lo,hi):
    return sum(c*(hi**(j+1)-lo**(j+1))/(j+1) for j,c in enumerate(p))


def weighted(p,k,lo,hi):
    """Integral of a polynomial times exp(-k*q), hi=None means infinity."""
    def tail(x):
        if x is None:
            return I(0)
        coeff=sum(c*sum(Q(factorial(j),factorial(i))*x**i/k**(j+1-i)
                        for i in range(j+1)) for j,c in enumerate(p))
        return exp(-k*x)*coeff
    return tail(lo)-tail(hi)


def short(t=Q(1,50)):
    # A piecewise affine mask multiplying the reference profile.
    h=Q(1,2)
    pieces=[(0,a-h,[1,0]),(a-h,a,[a/h,-1/h]),(a,b,[0,0]),
            (b,b+h,[-b/h,1/h]),(b+h,None,[1,0])]
    gap=I(0)
    grad=I(0)
    for lo,hi,(c,d) in pieces:
        c,d=Q(c),Q(d)
        w=[1-c,-d]
        g=[d-c/2,-d/2]
        gap+=weighted([0]+product(w,w),Q(1),Q(lo),hi)
        grad+=weighted([0,0]+product(g,g),Q(1),Q(lo),hi)
    relative=gap+t*grad
    return relative, gap, grad


def long():
    require(knots[0]==0 and all(l<r for l,r in pairwise(knots)),"ordered knots")
    require(len(rates)==len(table) and min(rates)>0,"positive rates")
    require(all(len(row)==len(knots) and row[6]==row[7]==row[-1]==0 for row in table)
            and knots[6:8]==[a,b],"vanishing on the whole contact interval")
    L=I(0)
    norm=grad=primitive=Q(0)
    G=[Q(0)]*len(rates)
    for m,(lo,hi) in enumerate(pairwise(knots)):
        f=[]
        F=[]
        for i,row in enumerate(table):
            v=Q(row[m],10**7)
            d=(Q(row[m+1],10**7)-v)/(hi-lo)
            c=v-lo*d
            f.append([c,d])
            F.append([G[i]-c*lo**2/2-d*lo**3/3,0,c/2,d/3])
            G[i]+=integrate([0,c,d],lo,hi)
        f0=[sum(x) for x in zip(*f)]
        L+=weighted([0]+f0,Q(1,2),lo,hi)
        norm+=integrate([0]+product(f0,f0),lo,hi)
        for i,x in enumerate(rates):
            for j,y in enumerate(rates):
                grad+=f[i][1]*f[j][1]*(hi**3-lo**3)/(3*(x+y))
                # Sum over ordered pairs. Twice integral f_i * G_j
                # includes the full tail of G_i*G_j/q^2 by parts.
                primitive+=x*y*integrate(product(f[i],F[j]),lo,hi)/(2*(x+y))
    D=norm/2+grad+primitive
    return 1-2*L+D,L,I(norm),I(grad),I(primitive),I(D)


def main():
    E=pi/32
    instant=weighted([0,1],Q(1),a,b)
    R,gap,grad=short()
    H,L,N,K,M,D=long()
    print("initial kinetic energy",E.show(12))
    print("instantaneous fraction",instant.show(12),"instantaneous work",(E*instant).show(12))
    print("short gap",gap.show(12),"gradient",grad.show(12))
    print("all-time coefficients L, N0, spatial, time, D",
          *[x.show(12) for x in (L,N,K,M,D)])
    print("time .02 work",(R*E).show(12),"stored at .90",(R*E*eff).show(12))
    print("any duration work",(H*E).show(12),"stored at .90",(H*E*eff).show(12))
    require(R*E<I(".0087") and H*E*eff<I(".02356"),"work certificate")


if __name__=="__main__":
    main()
