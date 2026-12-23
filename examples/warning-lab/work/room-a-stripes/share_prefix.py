"""Verify the two extremal cutoffs by fixing the HIGH bits first.
Only reads the 83-bit witness list. No imports from its generator.
Run with --record once, without arguments to replay or --probe to inspect.
"""
from functools import cache
from hashlib import sha256
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve()
R=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
SOURCE=R/'share-check.json'
OUT=R/'share-prefix.json'


def require(test,reason):
    if not test:raise ArithmeticError(reason)


def solve(rows,n,b,d):
    """For 0<=x<2^j, solve b*x - d*(periodic matches below x
    from widths <=j, plus a list of one-off matches below x).
    One-off matches come from wider words after fixing high bits.
    """
    layers=[[] for j in range(n+1)]
    for x,e,*_ in rows:
        require(0<=x<1<<e and 1<=e<=n,'word')
        layers[e].append(x)
    constant=[0]
    for j in range(1,n+1):
        constant.append(2*constant[-1]+len(layers[j]))

    def halves(j,pins):
        mid=1<<(j-1)
        marks=pins+tuple(layers[j])
        left=tuple(x for x in marks if x<mid)
        right=tuple(x-mid for x in marks if x>=mid)
        return left,right,mid*b-d*(constant[j-1]+len(left))

    @cache
    def peak(j,pins):
        if not j:return 0,0
        lo,hi,step=halves(j,pins)
        v,x=peak(j-1,hi)
        return max(peak(j-1,lo),(v+step,x+(1<<(j-1))))

    def last(j,pins,score):
        if not j:
            require(score>=0,'invalid leaf')
            return 0
        lo,hi,step=halves(j,pins)
        if score+step+peak(j-1,hi)[0]>=0:
            return (1<<(j-1))+last(j-1,hi,score+step)
        return last(j-1,lo,score)

    v,x=peak(n,())
    delta=b*(1<<n)-d*constant[n]
    info=dict(peak=v,at=x,nodes=peak.cache_info().currsize,change=delta)
    if delta<0:
        cycles=v//(-delta)
        info['last']=(cycles<<n)+last(n,(),cycles*delta)
    peak.cache_clear()
    return info


def audit():
    report=json.loads(SOURCE.read_bytes())
    n=report['width']
    rows=report['words']
    require(n==83 and len(rows)==1112,'table')
    b=61890312227474923184
    d=10**21
    magnitude=598566371486443418719064
    require(sum(1<<(n-e) for _,e,*_ in rows)==magnitude,'mass')
    exact=solve(rows,n,magnitude,1<<n)
    bound=solve(rows,n,b,d)
    for answer,name in [(exact,'discrepancy'),(bound,'decimal')]:
        require((answer['peak'],answer['at'])==(report[name]['maximum'],report[name]['at']),'extremum')
    require(bound['last']==report['decimal']['last']==37033281149735442691022,'last')
    require(exact['change']==0 and 35<<n<exact['peak']<36<<n,'discrepancy')
    # Exhaust the same recurrence on short versions with a small negative
    # increment per period, so some failures reappear after the first period.
    small=[]
    for j in range(7,18):
        use=[word for word in rows if word[1]<=j]
        matches=set()
        for z,e,*_ in use:matches.update(range(z,1<<j,1<<e))
        d0=1<<j
        b0=len(matches)-1
        count=0
        values=[]
        for x in range(d0):
            values.append(b0*x-d0*count)
            count+=int(x in matches)
        info=solve(use,j,b0,d0)
        top=max((v,x) for x,v in enumerate(values))
        last=max((v//d0)*d0+x for x,v in enumerate(values) if v>=0)
        require((info['peak'],info['at'])==top and info['last']==last,('brute force',j))
        small.append([j,count,info['nodes'],last])
    return dict(scope='Extrema for the listed finite rule only.',exact=exact,decimal=bound,brute=small,
                sha256={f.name:sha256(f.read_bytes()).hexdigest() for f in [SOURCE,HERE]})


if __name__=='__main__':
    data=audit()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==data,'record changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    print(data)
