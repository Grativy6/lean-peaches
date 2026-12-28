"""Exact checks of the volunteered message, two clerks and missing zeroes.

Only Python's standard library is needed. The general argument is in RETURN.md.
"""
from fractions import Fraction as F
from itertools import product
from math import comb,isqrt

def check(value):
    if not value:raise ValueError("unexpected result")

def first():
    all_states=[(g,w) for g,w in product(range(4),[False,True]) if w or g<2]
    def key(g,w):return (int(w),int(w and g>=1),int(w and g>=2),int(g==3))
    def inspect(label,states):
        words=set(key(g,w) for g,w in states)
        sizes=[len(set(col)) for col in zip(*words)]
        print(label,len(states),'histories',len(words),'distinct answer vectors',sizes)
        return words,sizes
    a=inspect('Clean photo',all_states)
    b=inspect('Opportunity plus silence',all_states)
    check(a==b and len(all_states)==6 and len(a[0])==5)
    for lo in [0,1]:
        states=[(g,w) for g,w in all_states if w and g>=lo]
        words,sizes=inspect('Heard, minimum grains '+str(lo),states)
        check(len(words)==len(states)==4-lo and sizes==[1,2-lo,2,2])
        # For the promised post-wipe report, consider every one-bit pre-wipe code.
        for bits in product([0,1],repeat=4):
            check(len({bits[g] for g,w in states})<len(words))
        check(len({(g//2,g%2) for g,w in states})==len(words))
    print('PASS fixed envelope needs two bits. If the question is known, use log2 of its answer count.')

def mix(n,p,q,t):
    return tuple(comb(n,i)*((1-t)*p**i*(1-p)**(n-i)+t*q**i*(1-q)**(n-i)) for i in range(n+1))

def positive(v):
    return tuple(x/(1-v[0]) for x in v[1:])

def posterior(s):
    p,q,t=s
    return 3*t*q*(1-q)**2/mix(3,p,q,t)[1]

def moment(row,j):
    n=len(row)-1
    return sum(comb(k,j)*row[k] for k in range(n+1))/comb(n,j)

def solve(u,v,w):
    D=v-u*u
    check(D>0)
    S=(w-u*v)/D
    P=S*u-v
    delta=S*S-4*P
    root=F(isqrt(delta.numerator),isqrt(delta.denominator))
    check(root*root==delta and root>0)  # This tiny reader tests rational inputs with rational roots.
    p,q=(S-root)/2,(S+root)/2
    t=(u-p)/(q-p)
    check(0<p<q<1 and 0<t<1)
    return p,q,t

def full(row):
    check(len(row)>=4 and sum(row)==1)
    s=solve(*(moment(row,j) for j in [1,2,3]))
    check(mix(len(row)-1,*s)==row)
    return s

def filed(row):
    check(len(row)>=4 and sum(row)==1)
    bins=(F(0),)+row
    r=moment(bins,1)
    p,q,weight=solve(*(moment(bins,j)/r for j in [2,3,4]))
    t=(weight/q)/((1-weight)/p+weight/q)
    s=p,q,t
    check(positive(mix(len(row),*s))==row)
    return s

def second(u,v,p):
    q=(v-u*p)/(u-p)
    return p,q,(u-p)/(q-p)

def name(values):return ', '.join(map(str,values))

def main():
    first()
    A=tuple(F(i,48) for i in (19,18,11))
    B=tuple(F(i,192) for i in (55,63,45,29))
    s=full(B)
    check(s==(F(1,4),F(3,4),F(1,3)) and mix(2,*s)==A)
    check(tuple(moment(B,j) for j in [1,2,3])==(F(5,12),F(11,48),F(29,192)))
    print('Full row recovers p, q, prior',name(s))
    joint={}
    for peach,pear,bell in product((0,1),repeat=3):
        k=peach+pear+bell
        p,q,t=s
        joint[peach,pear,bell]=(1-t)*p**k*(1-p)**(3-k)+t*q**k*(1-q)**(3-k)
    # Direct eight-pattern mixture, independent of the cumulative calculation.
    check(tuple(192*v for v in joint.values())==(55,21,21,15,21,15,15,29))
    silent,spoken=[tuple(sum(v for (i,j,l),v in joint.items() if i+j==k and l==b)
                         for k in range(3)) for b in [0,1]]
    check(tuple(192*x for x in spoken)==(21,30,29))
    check(tuple(192*x for x in silent)==(55,42,15))
    check(spoken[0]/B[1]==F(1,3) and posterior(s)==F(1,7))
    print('One speaker. Bell',spoken[0]/B[1],'excavation',posterior(s))
    mismatch=sum(v for (i,j,l),v in joint.items() if i!=l)
    check(mismatch==F(3,8))
    print('Under conditional iid, disagreement',mismatch)
    def drop(v):
        return tuple(((3-i)*v[i]+(i+1)*v[i+1])/3 for i in range(3))
    copy=(A[0],A[1]/2,A[1]/2,A[2])
    check(drop(B)==A and tuple(192*x for x in drop(copy))==(88,48,56))
    check((copy[0],copy[1]+copy[2],copy[3])==A)
    print('Named removal after copying',name(x*192 for x in A),'random removal',name(x*192 for x in drop(copy)))
    s2=second(F(5,12),F(11,48),F(1,8))
    check(mix(2,*s2)==A and mix(3,*s2)!=B and posterior(s2)==F(2057,3429))
    print('Full two-count alternative',name(s2),'excavation given one of three',posterior(s2))
    p,q,t=second(F(11,20),F(29,80),F(1,3))
    s3=p,q,(t/q)/((1-t)/p+t/q)
    check(s3==(F(1,3),F(43,52),F(2197,9163)) and posterior(s3)==F(27,539))
    check(all(positive(mix(n,*s3))==positive(mix(n,*s)) for n in (1,2,3)))
    check(mix(3,*s3)[0]!=B[0] and positive(mix(4,*s3))!=positive(mix(4,*s)))
    print('Filed three-count alternative',name(s3),'excavation given one of three',posterior(s3))
    for x in [s,s2,s3]:
        check(full(mix(3,*x))==filed(positive(mix(4,*x)))==x)
    print('PASS a fourth independent voice or restore the zero fraction, three exact examples each')

if __name__=='__main__':main()
