"""Checks of the two edges of the asymptotic argument in limits.md."""
from fractions import Fraction as Q
from math import comb,pi,e,sqrt,exp,log


def trace(n,degree):
    # Diagonal of x^j in the Laguerre basis, including paths above n-1.
    weights=[0]*(degree+1)
    for k in range(n):
        vec={k:1}
        for j in range(degree+1):
            weights[j]+=vec.get(k,0)
            out={}
            for p,v in vec.items():
                for q,f in ((p-1,-p),(p,2*p+1),(p+1,-p-1)):
                    if f:
                        out[q]=out.get(q,0)+f*v
            vec=out
    return [Q(w,n**(j+1)) for j,w in enumerate(weights)]


def paths(j):
    v={0:1}
    for _ in range(j):
        w={}
        for k,a in v.items():
            for l,f in ((k-1,-1),(k,2),(k+1,-1)):
                w[l]=w.get(l,0)+f*a
        v=w
    return v[0]


def data(m):
    # Numerical scaling check by the ordinary polynomials at 2m.
    # Rescale both recurrence values together to avoid overflow.
    p,x=1.,2*m
    a=1.-x
    scale=0
    for j in range(1,m):
        p,a=a,((2*j+1-x)*a-j*p)/(j+1)
        if max(abs(a),abs(p))>1e90:
            p*=1e-90
            a*=1e-90
            scale+=1
    return exp(180*scale*log(10)-x+log(m*(a*a+p*p)))


def main():
    for j in range(25):
        assert paths(j)==comb(2*j,j)
    target=[Q(comb(2*j,j),j+1) for j in range(7)]
    print("fixed-moment limiting values",*[int(x) for x in target])
    errors=[]
    for n in [16,64,256,1024]:
        y=trace(n,6)
        assert y[0]==1 and y[1]==1 and y[2]==2
        errors.append(max(abs(a/b-1) for a,b in zip(y,target)))
        print("trace",n,"largest relative discrepancy for 0..6",float(errors[-1]))
    assert all(b<a for a,b in zip(errors,errors[1:]))
    for m in [64,256,1024,4096,16384]:
        print(m,"diagonal/m at 2m",format(data(m),".10f"))
    print("1/pi",1/pi,"count coefficient",pi/(8*e),"radius coefficient",sqrt(pi/2)/e)


if __name__=="__main__":
    main()
