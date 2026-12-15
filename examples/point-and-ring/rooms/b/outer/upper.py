"""Five polynomial competitors for the global single-reading upper bound.
All certificate comparisons use directed integer arithmetic. See upper.md.
"""
from arith import I,Q,K,exp,qcharge,require
from lower import cover

# Weighted-power coordinates, before normalization. A small deliberate
# change in the constant gives a strict external competitor in each case.
rows=[
 [707486645,296656316,219042986,205852829,42474580,11960409,4245370,
  -680042,541380,-157997,41409,-1757,-5707,4766],
 [654466722,-208072867,-310356028,-125004095,-131864265,-75055301,-36993277,
  -18749470,-6667740,-2771111,-822678,-264004,-79208,-14366],
 [25,-67],
 [580,-500,-140,-35,-120,20],
 [620,-360,-270,-50,-130,-30]]
witness=[None,"5.39955","3.76","4.68","4.99"]
limit=I(".0009342")


def unit(row):
    scale=I(sum((j+1)*x*x for j,x in enumerate(row))).sqrt()
    return [I(x)/scale for x in row]


def wave(x,w,shift=0):
    u=I(0)
    for k in range(len(x)-1,shift,-1):
        u=(x[k]+u)*w/(k-shift)
    return u+x[shift]


def slope(x,w):
    return (1-2*w)*wave(x,w)+2*w*wave(x,w,1)


def check_rows():
    for i,row in enumerate(rows):
        x=unit(row)
        if not i:
            # Strictly increasing tangential speed up to and including 3.
            n,j=cover(lambda w:slope(x,w)>0,0,Q(9,8))
            print(i+1,"positive derivative",n,j,"at boundary",slope(x,I(9)/8).show(12))
            continue
        def sq(w):
            return w*exp(-2*w)*wave(x,w)**2
        at=I(witness[i])**2/8
        competitor=sq(at)
        def bigger(w):
            if competitor>sq(w):
                return True
            mid=I.raw((w.a+w.b)//2,(w.a+w.b)//2)
            deriv=exp(-2*w)*wave(x,w)*slope(x,w)
            return competitor>sq(mid)+(w-mid)*deriv
        n,j=cover(bigger,0,Q(9,8))
        print(i+1,"external comparison",n,j,"witness radius",witness[i])

def fields(y,z,deriv=False):
    p=2*y-1
    k=2*y*z
    d=p*p
    g,f=I(0),I(1)
    Y,Z=[g],[g]
    base=[f]
    for i in range(1,14):
        u=k/i-2*p
        if deriv:
            Y.append((2*z/i-4)*f+u*Y[-1]-(4*p*g+d*Y[-2] if i>=2 else 0))
            Z.append(2*y/i*f+u*Z[-1]-(d*Z[-2] if i>=2 else 0))
        g,f=f,u*f-d*g
        base.append(f)
    return base,Y,Z


def dot(x,L):
    return sum((a*b for a,b in zip(x,L)),I.raw(0,0))


def control_grid():
    from functools import lru_cache
    from arith import pi
    vectors=[unit(row) for row in rows]
    # A fixed convex lower bound on the maximum. Helpful where two examples tie.
    mix=[(14*a+86*b)/100 for a,b in zip(vectors[0],vectors[1])]
    target=limit**2
    @lru_cache(maxsize=16000)
    def fy(a,b):
        y=I.raw(a,b)
        # Charge falls with y.
        hi=qcharge(I.raw(a,a))
        lo=qcharge(I.raw(b,b))
        j=I.raw(max(0,lo.a),hi.b)
        return y**3*j/256,(3*y*y*j-pi*y**6*exp(-2*y)/16)/256

    @lru_cache(maxsize=16000)
    def fz(a,b):
        z=I.raw(a,b)
        t=exp(-2*z)
        return z*t,(1-2*z)*t

    def test(y,z):
        A,Ay=fy(y.a,y.b)
        B,Bz=fz(z.a,z.b)
        U=A*B
        if U<target:
            return 1
        base=fields(y,z)[0]
        if U.b<=0:
            return 1
        need=(1-limit/I.raw(U.b,U.b).sqrt()).b
        bounds=[]
        for x in vectors:
            L=dot(x,base)
            if L.a>need or -L.b>need:
                return 2
            bounds.append(L)
        if y.b-y.a>K//16 or z.b-z.a>K//8:
            return 0
        # Taylor bound for U*(1-M)^2 using the interval-valued first
        # derivatives on the box and the function at the exact midpoint.
        mid=lambda v:I.raw((v.a+v.b)//2,(v.a+v.b)//2)
        a,b=mid(y),mid(z)
        mc=fields(a,b)[0]
        H=fy(a.a,a.b)[0]*fz(b.a,b.b)[0]
        _,Y,Z=fields(y,z,True)
        choices=[mix] if 7*K//10<y.a<8*K//10 and K//2<z.a<K else []
        choices.append(max(vectors,key=lambda v:abs(dot(v,mc).a)))
        for v in choices:
            m=dot(v,mc)
            if m.a<0:
                v=[-q for q in v]
                m=-m
            M=1-dot(v,base)
            F=H*(1-m)**2
            if F.a>target.b:
                continue
            Fy=Ay*B*M**2-2*U*M*dot(v,Y)
            Fz=A*Bz*M**2-2*U*M*dot(v,Z)
            if F+Fy*(y-a)+Fz*(z-b)<target:
                return 3
        return 0

    # The remaining tail z>=5 already has signal smaller than the allowance.
    require(qcharge(I(0))*8*5*exp(-10)/256<target,"tail")
    counts=[0,0,0,0]
    high=0
    todo=[(I(0,2),I(0,5),0)]
    while todo:
        y,z,depth=todo.pop()
        passed=test(y,z)
        counts[passed]+=1
        if passed:
            high=max(depth,high)
            continue
        require(depth<58,(y.show(),z.show()))
        if counts[0]%50000==0:
            print("progress",counts,"depth",high,flush=True)
        if 2*(y.b-y.a)>z.b-z.a:
            a=(y.a+y.b)//2
            todo.extend([(I.raw(y.a,a),z,depth+1),(I.raw(a,y.b),z,depth+1)])
        else:
            b=(z.a+z.b)//2
            todo.extend([(y,I.raw(z.a,b),depth+1),(y,I.raw(b,z.b),depth+1)])
    print("splits, credit bound, direct, centered",counts,"depth",high)
    print("global one-reading ceiling",limit.show(8))


if __name__=="__main__":
    check_rows()
    control_grid()
