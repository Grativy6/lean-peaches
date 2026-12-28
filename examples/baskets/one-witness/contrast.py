"""A nearby ellipse for which mixing precisions has an observable consequence."""
from grid import *
RIVAL=tuple(t+z for t,z in zip(EARLY,(150000000,0,0,-30000000*8447,0,1500000*8447**2-17000000),strict=True))
x0,y0=1689389090,-172704271
def raw(i,k):
    s=1396*k;w=s-497*i
    a,b,c,d=641*s-w,148*s+w,396*s-w,438*s+w
    u,v=308*a-379*b,874*d+1078*c
    return c*u+a*v,d*u-b*v,2*(a*d+b*c)
def inside(num,den,d):
    return (2*num*10**d+den)//(2*den)
def window(d):
    scale=10**d
    def ceil_time(axis,index):
        l,r=0,scale
        while l<r:
            m=(l+r)//2;t=raw(m,scale)
            if t[axis]*G>index*t[2]:r=m
            else:l=m+1
        return l
    return ceil_time(1,y0),ceil_time(0,x0)-1
if __name__=='__main__':
    import sys
    sys.path.insert(0,str(kit/'every-square'))
    import data as coarse
    coarse.E=RIVAL
    need(coarse.H==H and value(H,x0,y0)>0>value(RIVAL,x0,y0),'order change')
    print('digits,first,last,a,m,b')
    for d in range(7):
        for l,h,a,m,b in coarse.greedy(10**d):
            need(l<h and coarse.check(10**d,l,h,a,m,b),(d,l,h))
            print(d,l,h,a,m,b,sep=',')
