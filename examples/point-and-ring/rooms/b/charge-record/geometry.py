"""Outward rational boxes for the time, contact radius and candidate
peak radius. Uses the original one-point power-series interval helper.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"outer"))
from arith import I,exp,P,require,pi

times=(Q(7,4),Q(44,25))
squares=(Q(39,20)**2,Q(41,20)**2)
b=I(1)/2


def pieces(a,d,n):
    for i in range(n):
        yield I(a+(d-a)*i/n,a+(d-a)*(i+1)/n)


def norm_bound():
    # Cauchy price of any one velocity functional in this rectangle.
    todo=[(*times,*squares,0)]
    count=0
    depth=0
    upper=0
    while todo:
        a,d,l,r,j=todo.pop()
        t,q=I(a,d),I(l,r)
        p=(3-t)/(1+t)
        z=q/(4*(t-1))
        N=exp(-2*p*z)*P(z*z)/(1-p*p)**2
        if N<I("1.054"):
            count+=1
            depth=max(depth,j)
            upper=max(upper,N.b)
            continue
        require(j<24,("norm depth",a,d,l,r))
        if 8*(d-a)>r-l:
            mid=(a+d)/2
            todo.extend([(a,mid,l,r,j+1),(mid,d,l,r,j+1)])
        else:
            mid=(l+r)/2
            todo.extend([(a,d,l,mid,j+1),(a,d,mid,r,j+1)])
    print("norm leaves",count,"max depth",depth,"upper",I.raw(upper,upper).show(8))


def U(p,k,w):
    return w.sqrt()*exp(-(1+p)*w)*P(k*w)


@lru_cache(maxsize=None)
def cov(a,d):
    w=I.raw(a,d)
    return w*exp(-2*w)*P(w*w),(b*w).sqrt()*exp(-b-w)*P(b*w)


def compare():
    bb=cov(b.a,b.b)[0]
    data=[]
    for t in pieces(*times,3):
        for q in pieces(*squares,10):
            p=(3-t)/(1+t)
            k=2*q/(1+t)**2
            data.append((p,k,U(p,k,b)))
    N=I("1.054")
    # W(r)=(1+r²/R²)^(-1/2), R=200 or larger. Free L2 second moments
    # bound the weighted norm penalty by 17^2/(2R^2) for w<=16.
    R=200
    cost=I(17)**2/(2*R*R)

    def check_piece(w,p,k,base):
        W=U(p,k,w)
        ww,bw=cov(w.a,w.b)
        for sign,lamb in [(1,2),(-1,1)]:
            C=base-sign*W
            S=bb+ww-2*sign*bw
            if not N+cost-2*lamb*C+lamb**2*S<(I(".958")-lamb*I(".01"))**2:
                return False
        return True

    for name,a,d in [("inner",Q(0),Q(1,8)),("outer",Q(9,8),Q(16))]:
        todo=[(a,d,0)]
        n=depth=0
        while todo:
            l,r,j=todo.pop()
            w=I(l,r)
            if all(check_piece(w,*v) for v in data):
                n+=1
                depth=max(depth,j)
            else:
                require(j<30,("comparison depth",l,r))
                mid=(l+r)/2
                todo.extend([(l,mid,j+1),(mid,r,j+1)])
        print(name,"contact boxes",len(data),"radial leaves",n,"total",len(data)*n,"depth",depth)

    # Bounds for all times and test radii, including the half-line w>=16.
    require(all(x>I(".43") for _,_,x in data),"center inner product")
    Nw=N*(1+I(6)/(2*R*R))
    require(Nw<I("1.03")**2,"L weighted norm")
    require(I("5.73")*N<I("2.5")**2,"L moment")
    require(bb*8<I("1.415")**2,"center moment")
    require(132*I(".25")<I("5.745")**2,"exterior moment")
    require(I("2.5")+2*(I("1.415")+I("5.745"))<17,"triangle")
    require((1-exp(-I(".01")))**2*I(".25")*(1+I(132)/(2*R*R))<I(".005")**2,
            "terminal perturbation")
    center=N-2*I(".43")+bb+cost
    # 1/(2 sqrt(pi)) < .29 and sqrt(8w+4) <= 3 sqrt(w).
    require(I(".29")**2*4*pi>1,"heat tail constant")
    far=I(".29")*(I(1)/4+I(3)/R)
    require(far<I(".08"),"tail norms")
    require(center.sqrt()+far.sqrt()<I(".948"),"tail gap")
    print("weight cost",cost.show(7),"norm^2",Nw.show(7))
    print("tail triangle both signs", (center.sqrt()+far.sqrt()).show(9))


def main():
    norm_bound()
    compare()


if __name__=="__main__":
    main()
