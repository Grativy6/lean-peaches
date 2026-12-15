"""Rational budget arithmetic and direct checks on finite signed mixtures."""
from random import Random
from fractions import Fraction as Q
from directions import A,B,pressure,primitive,cost,branches,times,require,I,exp


def test_budget():
    original=[(Q(2),Q(1))]
    rows=[pressure(original,s) for s in (0,1,A,B)]
    rows+= [primitive(original,s)-primitive(original,t) for s,t in
            [(0,A),(3,2*A+1),(0,B),(3,2*B+1)]]
    weights=[81,324,-Q(6723,16),18,-Q(83,2),Q(83,2),1,-1]
    price=sum(abs(c)*v for c,v in zip(weights,rows))
    assert price==Q(6457,576)
    final=price*Q(16,45)/10**8
    require(I(86*final)*1024*exp(I(1))<I(".0985")**2,"42 slots")
    print("readings",*[str(v) for v in rows])
    print("joint tolerance price",price,"D3 upper",str(final),"at 10 ppb")
    q=Q(1,10**20)
    K=10**6
    assert q+K*(2*q)**2<2*q and 4*K*q<1
    shift=sum(cost(t) for t in [Q(0),Q(1),A,B])*12*K*q
    assert shift<Q(".004")
    assert 2*K*(2*q)**2<q*Q("9e-12")
    assert 2*Q(6)*2*q<Q(197,1000)*Q(1,64)
    print("deletion sign error / epsilon² below",float(shift),"peak slope remains positive")
    # Every pressure gradient has a pole not shared with any other row.
    widths=list(range(1,9))+[100*j for j in range(1,9)]
    knots={2*t for t in times}
    shifts=[x+4*t for x in widths for t in (0,1,A,B)]
    for t in (0,1,A,B):
        pole=800+4*t
        assert pole not in knots and shifts.count(pole)==1
    print("four distinct unshared pressure poles",*(str(800+4*t) for t in (0,1,A,B)))


def random_pairs():
    rng=Random(137)
    for _ in range(125):
        f=[(Q(rng.randrange(1,75),rng.randrange(1,9)),Q(rng.randrange(-8,9),5))
           for j in range(6)]
        # Direct Gaussian pairings against the three-period inequality.
        x,y,z=branches(f)
        t=Q(rng.randrange(5,12),4)
        v=t+Q(rng.randrange(1,24),100)*(3-t)
        gap=pressure(f,t)-pressure(f,v)
        assert 0<=gap<=6*(v-t)*(pressure(f,0)-pressure(f,1))
        C=f+[(Q(2),Q(1))]
        ref=[(Q(2),Q(1))]
        def P(s):
            return pressure(C,s)-pressure(ref,s)
        def J(s,t):
            return primitive(C,s)-primitive(C,t)-primitive(ref,s)+primitive(ref,t)
        measured=81*P(0)+324*P(1)-Q(6723,16)*P(A)+18*P(B)
        measured+=Q(83,2)*(J(3,2*A+1)-J(0,A))+J(0,B)-J(3,2*B+1)
        assert measured==Q(83,2)*(x-y)-(x-z)
        assert measured>=Q(45,16)*pressure(f,A)
    print("125 signed rational controls on the joint score and loss inequality")


if __name__=="__main__":
    test_budget()
    random_pairs()
