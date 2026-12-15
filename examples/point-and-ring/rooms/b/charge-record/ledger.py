"""Interval checks for the load, two record fractions and the two thresholds."""
from geometry import I, Q, exp, pi, require, times, squares

a,b=map(I,squares)
lo,hi=(I(2)+2*I(t) for t in times)


def primitive(q):
    def z(u):
        return (1/u+1/q)*exp(-2*q/u)
    return z(hi)-z(lo)


bench=pi/8*(primitive(a)-primitive(b))
energy=pi/128
beta=bench/energy
require(I(".00051988")<beta and beta<I(".00051989"),"strength")
print("reference ring benchmark",bench.show(15))
print("beta",beta.show(12),"first maximum rate",(50*beta).show(9))

# Per-unit ring strength, valid as the simultaneous loads shrink.
late=(1-I(".001"))*I(".99")**2
early=1/(I(".995")**2)
require(late>I(".979"),"reference ring")
passed=I(".997")/I("1.003")*(1+I(".979")/early)
inferred=I("1.955")*I(".997")/I("1.003")-1
require(passed>I("1.955") and inferred>I(".94"),"two readings")
require(I(".969")**2<I(".94") and I(".969")-I(".0103")>I(".958"),"contact")
print("reference ratio lower",passed.show(10),"implied D/A lower",inferred.show(10))

# W >= 1-q/(2R²). The q-weighted mean of q in a Gaussian of width u is u.
def first_lower(u):
    return (1-I(".001"))*(1-I(u)/(2*200**2))*(I(4)/u)**2


ref0=first_lower(4)
refshare=I.raw((ref0/(1+ref0)).a,(early/(early+I(".979"))).b)
wide0=first_lower(102)
wide1=(hi/I("103.5"))**4*exp(2*b*(1/lo-1/I("103.52")))
wideshare=wide0/(wide0+wide1)
require(I(".499")<refshare and refshare<I(".508") and wideshare>I(".977"),"marks")
require(I(".989")*I(53).sqrt()*exp(-I(".5"))>3,"wide misses the band")
require((1-I(".001"))*I(".99")>I(".989"),"combined attenuation")
print("first fraction for reference",refshare.show(7))
print("wide first fraction lower",wideshare.show(7))
print("wide D/A upper",(wide1/wide0).show(8))

# A finite signed row (binomial expansion) with a peak far from the origin.
# M >= 100 and n=floor((M/100)^2). On |r-M|<=10, 1-(2x-1)^2 >= 1-(42/M)^2.
require(1-Q(42,100)**2>Q(82,100),"shell height")
require(Q(82,100)*Q(88,100)>Q(72,100),"remote lower")
require(exp(I(".5"))<2 and exp(I(1))>2,"log 2 bracket")
print("unattenuated shell fraction lower",1-Q(42,100)**2,"after heat",Q(82*88,10000))
