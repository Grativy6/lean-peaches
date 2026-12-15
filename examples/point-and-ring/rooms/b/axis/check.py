"""A rational certificate for one finite timetable and three pencil examples.
Python standard library only. Read finite.md for the Jacobian and the fixed point.
All angular, pressure and energy responses are derived from the board's formulas.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def expneg(x):
    """Bounds from the two partial sums ending at 111 and 110.
    For 0 <= x <= 2, terms after the first decrease in absolute value.
    """
    check(0<=x<=2, "alternating series")
    total=Q(1)
    term=Q(1)
    for i in range(1,112):
        term *= -x/i
        total += term
    return total, total-term


def rounded(lo,hi):
    if hi < lo:
        lo,hi=hi,lo
    z=(lo*scale)//1
    check(abs(hi-z/scale_q) <= 2/scale_q and abs(lo-z/scale_q) <= 2/scale_q,
          "enclosure too wide")
    return z


def entry(row,a):
    """All input and intermediate quantities are fractions."""
    kind,t,q=row
    u=a+2*t
    s=2+2*t
    if kind=="strength":
        return scale
    if kind=="energy":
        w=2/(u+s)**2       # E scaled by 2/pi
        return rounded(w,w)
    if kind=="slope":
        w=-16/(u+s)**3     # time derivative of E scaled by 2/pi
        return rounded(w,w)
    x=q/u
    w=1/u**2
    if kind=="pressure":
        x+=q/s             # pressure scaled by -2
        w=2/(u*s*(u+s))
    elif kind=="target":
        w*=1-8/u           # radial derivative of r*g at (t,r)=(3,2)
    else:
        check(kind in {"spin","velocity"},kind)
    lo,hi=expneg(x)
    return rounded(w*lo,w*hi)


def determinant(m):
    """Integer elimination with exact divisions."""
    a=[row[:] for row in m]
    n=len(a)
    last=sign=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            sign=-sign
        pivot=a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k],rest=divmod(a[i][k]*pivot-a[i][j]*a[j][k],last)
                check(rest==0,"non-exact division")
            a[i][j]=0
        last=pivot
    return sign*a[-1][-1]


def power_bound(x):
    n=0
    while x>10**n:
        n+=1
    return n


scale=10**120
scale_q=Q(scale)
rows=[("strength",0,0), ("energy",0,0), ("energy",3,0), ("slope",1,0),
      ("spin",3,0), ("velocity",0,1), ("velocity",3,4),
      ("pressure",0,0), ("pressure",1,0), ("pressure",3,4), ("target",3,4)]


def exact_table():
    n=len(rows)
    widths=[1+Q(i,n+1) for i in range(1,n+1)]
    # Promote t,q even in rows with a constant rational factor.
    a=[[entry((r,Q(t),Q(q)),w) for w in widths] for r,t,q in rows]
    size=abs(determinant(a))
    check(size>0,"rounded matrix singular")
    def minor(i,j):
        return determinant([r[:j]+r[j+1:] for k,r in enumerate(a) if k!=i])
    # Exact row norm of the inverse of a/scale. Its adjugate is transposed.
    m=Q(scale*max(sum(abs(minor(i,j)) for i in range(n)) for j in range(n)),size)
    err=m*2*n/scale_q
    check(err < Q(1,2),"Neumann bound")
    exponent=power_bound(m/(1-err))
    M=10**exponent
    # Q(x,x) is bounded in max norm by n^2 ||x||^2. Coefficients of
    # E, E', and -2p have modulus <=1 on this list of positive widths.
    k=power_bound(max(80*n,4*n*n*M))
    radius=Q(1,10**k)
    force=Q(1,10**(k+exponent+1))
    check(n*radius<Q(1,40),"unimodality")
    check(2*M*n*n*radius<=Q(1,2),"contraction")
    check(M*(force+n*n*radius**2)<radius,"self-map")
    print("rows",rows)
    print("widths",*[str(u) for u in widths])
    print("rounding error per entry <= 2e-120")
    print("inverse norm <= 10^"+str(exponent))
    print("coefficient max norm <= 10^-"+str(k))
    print("two opposite derivatives at radius 2, time 3: +/-10^-"+str(k+exponent+1))
    # Add the matched reading in place of the energy derivative.
    # At energy time 1 the linearized row divided by 2 equals spin at 3.
    for u in widths:
        check(1/(u+2+4*Q(1))**2 == 1/(u+2*Q(3))**2, "matched row")
    print("Matching the clock collapses the two first-order rows.")


def pencil():
    for x in [Q(3,4),Q(1),Q(5,4)]:
        t=1+2*x
        strength=x*x
        a=4*strength-2
        def spin(time):
            return strength/(a+2*time)**2
        energy_over_pi=strength**2/(8*(a+2)**2)
        q=(a+6)/2
        check(a>0 and energy_over_pi==Q(1,128),"energy")
        check(spin(t)==1/(2+2*t)**2,"spin")
        check(1-64*spin(3)==(1-4/q)**2,"deficit")
        check((t==3)==(q==4),"peak")
        print("t",t,"a",a,"C",strength,"E(1)/pi",energy_over_pi,"spin",spin(t),"peak q",q)
    # Two equal positive spin deficits at the matched time.
    for sign in [-1,1]:
        q=Q(4)/(1+sign*Q(1,10))
        a=2*q-6
        C=(a+2)/4
        check(C**2/(8*(a+2)**2)==Q(1,128),"energy held")
        check(64*C/(a+6)**2==Q(99,100),"one percent")
        print("one percent deficit, q",q,"a",a,"C",C)


if __name__=="__main__":
    pencil()
    exact_table()
    print("check.py",sha256(Path(__file__).read_bytes()).hexdigest())
