"""Independent finite-volume calculation of the loaded angular equation.

Each refinement halves both dr and dt. Solve for B,H,G separately, then
compute the two-reading root from the numerically integrated work forms.
This finite box does not include the distant peak. Its purpose is a cross-
check of the readings on the ring. All comparison proofs use the full space.
"""
from math import exp,pi,sqrt


def solve(k):
    dr=1/(20*k)
    dt=1/(128*k)
    n=16*20*k
    count=2*128*k
    times=(count//16,count//4,count)
    ring=range(39*k,41*k)
    q=[((i+.5)*dr)**2 for i in range(n)]
    f=[[exp(-z/2)/4 for z in q],[4*exp(-2*z) for z in q],
       [exp(-z/1e6)/5000 for z in q]]
    vol=[((j+1)**4-j**4)*dr**4/4 for j in range(n)]
    # Flux for half the radial Laplacian in four auxiliary dimensions,
    # with zero flux at r=0 and the remote computational boundary.
    l=[dt/4*(i*dr)**3/(dr*v) for i,v in enumerate(vol)]
    u=[dt/4*((i+1)*dr)**3/(dr*v) for i,v in enumerate(vol)]
    u[-1]=0.
    diag=[1+l[i]+u[i] for i in range(n)]
    pairs=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
    sums=[0.]*6
    save=[]
    for step in range(1,count+1):
        t=(step-.5)*dt
        gamma=.01*exp(-1/(32*t))
        d=diag.copy()
        for i in ring:
            d[i]+=dt*gamma/2
        # One tridiagonal solve per field for the implicit midpoint value.
        for i in range(1,n):
            d[i]-=l[i]*u[i-1]/d[i-1]
        fields=[]
        for row in f:
            mid=row.copy()
            for i in range(1,n):
                mid[i]+=l[i]*mid[i-1]/d[i-1]
            mid[-1]/=d[-1]
            for i in range(n-2,-1,-1):
                mid[i]=(mid[i]+u[i]*mid[i+1])/d[i]
            for i in range(n):
                row[i]=2*mid[i]-row[i]
            fields.append(mid)
        for j,(a,b) in enumerate(pairs):
            sums[j]+=2*pi*dt*gamma*sum(vol[i]*fields[a][i]*fields[b][i] for i in ring)
        if step in times:
            save.append(sums.copy())
    def ratio(idx,x):
        bb,bh,bg,hh,hg,gg=save[idx]
        return (bb+2*(x*bh+bg)+x*x*hh+2*x*hg+gg)/bb
    lo,hi=-.004,-.001
    for _ in range(50):
        x=(lo+hi)/2
        if ratio(0,x)>ratio(2,x):
            lo=x
        else:
            hi=x
    scale=1/sqrt(ratio(0,x))
    gaps=[1e6*(1-scale**2*ratio(i,x)) for i in range(3)]
    frac=save[0][0]/save[-1][0]
    assert abs(gaps[0])+abs(gaps[2])<1e-5
    assert -.0035<x<-.0017 and .9943<scale<.99474 and 492<gaps[1]<2731
    assert frac*.997/1.003>1/15
    print(f"{k} {dr:.6f} {dt:.7f} {x:.9f} {scale:.9f} {gaps[1]:.4f} {frac:.8f}")
    return gaps[1]


if __name__=="__main__":
    print("Refinement, dr, dt, x, scale, deficit(ppm) at 1/2, reference fraction")
    results=[solve(k) for k in (1,2,4)]
    assert abs(results[2]-results[1])<abs(results[1]-results[0])<20
