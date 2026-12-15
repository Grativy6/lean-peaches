"""Independent physical solve on the eight deletions.

No interpolation columns are imported. Use the derivative of each
measured functional at the original flow as a fixed inverse, and directly
re-evaluate the quadratic pressures at each trial. This is a numerical
control, separate from the exact signs and the fixed-point argument.
"""
from decimal import Decimal as D,localcontext
from math import prod


def inverse(rows):
    n=len(rows)
    a=[x+[D(int(i==j)) for j in range(n)] for i,x in enumerate(rows)]
    for j in range(n):
        k=max(range(j,n),key=lambda i:abs(a[i][j]))
        a[j],a[k]=a[k],a[j]
        s=a[j][j]
        assert s
        a[j]=[v/s for v in a[j]]
        for i in range(n):
            if i!=j:
                q=a[i][j]
                a[i]=[y-q*z for y,z in zip(a[i],a[j])]
    return [row[n:] for row in a]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def run():
    a,b=D("1.25"),D(2)
    widths=[D(k*g) for g in [1,100] for k in range(1,9)]
    ref=[D(int(x==2)) for x in widths]
    eps=D("1e-20")
    ps={"p0":D(0),"p1":D(1),"pA":a,"pB":b}
    turns={"toA":(D(0),a),"fromA":(D(3),2*a+1),
           "toB":(D(0),b),"fromB":(D(3),2*b+1)}
    wanted={"p0":1,"p1":1,"pA":-1,"pB":1,
            "toA":-1,"fromA":1,"toB":1,"fromB":-1}
    times=sorted(set(t for uv in turns.values() for t in uv)|set(ps.values()))
    def direction(W,s):
        return [s*prod(-x-2*t for t in times)/
                prod(y-x for y in W if x!=y) for x in W]
    low=direction(widths[:8],10)+[D(0)]*8
    high=[D(0)]*8+direction(widths[8:],160000)
    # Matrices for the physical quantities, all 16 starting widths retained.
    C={name:[[1/(2*(x+2*t)*(y+2*t)*(x+y+4*t)) for x in widths]
             for y in widths] for name,t in ps.items()}
    R={name:[(t-s)/((x+2*s)*(x+2*t)) for x in widths]
       for name,(s,t) in turns.items()}
    R["origin"]=[1/(2*x) for x in widths]
    def difference(name,f):
        if name in R:
            return dot(R[name],f)-dot(R[name],ref)
        return dot(f,[dot(row,f) for row in C[name]])-C[name][1][1]
    gradient={name:[2*x for x in C[name][1]] for name in ps}|R
    velocity=[(x-2)/(x+6)**3*(-4/(x+6)).exp() for x in widths]
    for lost in wanted:
        close="pA" if lost in ("p0","p1") else "p0"
        # Choose a pressure on the one fully surviving cycle.
        keys=[k for k in wanted if k!=lost and k!=close]+["origin"]
        inv=inverse([gradient[i][:7] for i in keys])
        def fit(u):
            f=[z+eps*((1-u)*x+u*y) for z,x,y in zip(ref,low,high)]
            for _ in range(9):
                vals=[difference(i,f) for i in keys]
                if max(map(abs,vals))<D("1e-76"):
                    break
                for j,row in enumerate(inv):
                    f[j]-=dot(row,vals)
            assert max(abs(difference(i,f)) for i in keys)<D("1e-70")
            return difference(close,f),f
        lo,hi=D(0),D(1)
        left,_=fit(lo)
        right,_=fit(hi)
        assert left*right<0
        for _ in range(74):
            middle=(lo+hi)/2
            val,f=fit(middle)
            if val*left>0:
                lo=middle
            else:
                hi=middle
        miss=difference(lost,f)
        err=max(abs(difference(k,f)) for k in wanted if k!=lost)
        slope=dot(velocity,f)
        assert miss*wanted[lost]>D("1e-48") and err<D("1e-59") and slope>D("1e-32")
        print(f"{lost:<6} mix {middle:.10f} max residual {err:.3E} missing {miss:+.6E} derivative {slope:+.6E}")


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=94
        run()
