"""Realize named withdrawal periods. The ratio D and initial record are given."""
from argparse import ArgumentParser
from itertools import product, combinations
from math import gcd, prod
from check import encode, decode


def blocks(d):
    """Return the full prime powers in d by trial division. Intended for small examples."""
    p=2
    out=[]
    while p*p<=d:
        if d%p==0:
            power=1
            while d%p==0:
                power*=p
                d//=p
            out.append((p,power))
        p+=1
    if d>1:
        out.append((d,d))
    return out


def ratios(n,D):
    """Assign each entire prime power to one name. With three names also check the line."""
    if n<3 or D<1:
        raise ValueError("At least three names and a positive ratio are needed")
    parts=blocks(D)
    for allocation in product(range(n),repeat=len(parts)):
        sizes=[1]*n
        for i,(_,power) in zip(allocation,parts,strict=True):
            sizes[i]*=power
        if n==3 and sum(sizes)!=2*max(sizes):
            continue
        yield tuple(sizes)


def impose(a,m,r,power):
    """Extend the congruence x = a mod m by x = r mod power, for coprime moduli."""
    if power==1:
        return a,m
    assert gcd(m,power)==1
    k=(r-a)*pow(m,-1,power)%power
    return a+m*k,m*power


def outside(value,D):
    """Remove every prime factor shared with D without factoring the possibly large value."""
    assert value>0
    while (g:=gcd(value,D))!=1:
        value//=g
    return value


def construct(d):
    """Produce distinct natural values with original period one and the prescribed periods."""
    n=len(d)
    if n<3 or min(d)<1 or any(gcd(a,b)!=1 for a,b in combinations(d,2)):
        raise ValueError("Need three or more pairwise coprime positive factors")
    if n==3:
        k=max(range(n),key=d.__getitem__)
        i,j=(u for u in range(n) if u!=k)
        if d[i]+d[j]!=d[k]:
            raise ValueError("Not the distances of three points")
        x=[0]*3
        x[k],x[j]=d[j],d[k]
        return x
    D=prod(d)
    rules=[(0,1)]*n
    for p,power in blocks(D):
        owner=next(i for i,a in enumerate(d) if a%p==0)
        second=[i for i in range(n) if i!=owner][1]
        # Outside the owner at least one entry is zero and one is p^e modulo p^(e+1).
        for i in range(n):
            residue=1 if i==owner else power if i==second else 0
            rules[i]=impose(*rules[i],residue,p*power)
    def past(a,m,limit):
        return a+(1+(limit-a)//m)*m
    x=[rules[0][0]]
    x.append(past(*rules[1],x[-1]))
    # No prime outside D can put all first n-1 entries together.
    avoid=outside(x[1]-x[0],D)
    x.append(past(*impose(*rules[2],x[0]+1,avoid),x[-1]))
    for i in range(3,n-1):
        x.append(past(*rules[i],x[-1]))
    # The remaining restrictions are coprime by the overlap argument on the first n-1.
    a,m=rules[-1]
    for drop in range(n-1):
        others=x[:drop]+x[drop+1:]
        period=gcd(*(b-others[0] for b in others[1:]))
        a,m=impose(a,m,others[0]+1,outside(period,D))
    x.append(past(a,m,x[-1]))
    return x


def realize(d,label,base=0,g=1):
    D=prod(d)
    if not (0<=label<D and 0<=base<g):
        raise ValueError("Use a permitted baseline and label")
    x=construct(d)
    packet=encode(x)
    assert packet["before"]==(0,1) and tuple(packet["periods"])==tuple(d)
    shift=(label-packet["label"])%D
    result=[base+g*(u+shift) for u in x]
    assert encode(result)==dict(before=(base,g),periods=[g*v for v in d],
                               label=label,labels_needed=D)
    return result


def summary(n,D):
    total=0
    sample=None
    for d in ratios(n,D):
        xs=realize(d,0)
        if sample is None:
            sample={"periods":d,"values":xs,"after":decode(encode(xs))}
        total+=1
    if n>=4:
        assert total==n**len(blocks(D))
    return dict(names=n,joint_over_original=D,possible_tables=total,
                full_profiles=total*D,example=sample)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("names",type=int,nargs="?",default=3)
    p.add_argument("ratio",type=int,nargs="?",default=30)
    opt=p.parse_args()
    if not __debug__ or opt.names<3 or opt.ratio<1:
        p.error("Use at least three names, a positive ratio and enabled assertions")
    print(summary(opt.names,opt.ratio))
