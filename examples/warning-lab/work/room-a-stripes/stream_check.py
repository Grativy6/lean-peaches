"""Bulk timing check using a shared root and two low calibrations.
No repeated full lifts per length. A nonsettled reading aborts the
calculation. Run normally to replay or use --short for a small test.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json,sys

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=ROOT/'stream.json'
PRIOR=ROOT/'ones-replay.json'
BASES=[138,394,650]
ONSET={138:41,394:46,650:41}
BASE_COST={138:4,394:0,650:5}
EVEN={138:4208,394:12350,650:8390}
ODD={138:12177,394:4035,650:7995}
MAXIMUM=32768
EXTRA=32


def check(ok,reason):
    if not ok:raise ArithmeticError(reason)


def v(x):
    check(x!=0,'zero has no finite valuation')
    return (x&-x).bit_length()-1


def value(k,a,n,e):
    """Return a numerator for 4H modulo 2^e, over a fixed odd
    denominator. Clear 2^40 before reading the valuation. A positive
    address is 2^n-2^40+a, always with n>=40. All terms j>=e+38
    vanish at this precision by the proved tail bounds. We require
    the finite cutoff to precede the address.
    """
    B=e+38
    check(B<1<<40 and n>=40 and (n>40 or B<a),'cut')
    mask=(1<<B)-1
    u,d=0,1
    # Strip the odd parts of the successive factorials in reverse.
    # (-2)^j / j! contributes (-1)^j 2^popcount(j) / odd(j!).
    for j in range(B-1,-1,-1):
        r=a-(1<<40)-j
        t=v(r)
        check(t<=40 and n>t,'denominator')
        r>>=t
        q=j+1
        d=d*(q//(q&-q))&mask
        add=d<<(40-t+j.bit_count())
        u=u*(k-j)&mask
        u=(u*r+(u<<(n-t))+(-add if j%2 else add))&mask
        d=(d*r+(d<<(n-t)))&mask
    check(d%2==1 and u%(1<<38)==0,'normalization')
    return u>>38


def solve(a,n,e):
    """Even input modulo 2^e. A finite secant proposes digits with
    generous guard bits. Every proposal is verified at full precision
    before it may supply a later step.
    """
    k=0
    h=1
    while h<min(28,e):
        y=value(k,a,n,h+1)
        check(y in (0,1<<h),'initial motion')
        k+=y
        h+=1
    while h<e:
        b=min(e,2*h-8)
        m=1<<(b-h)
        z=value(k,a,n,b)
        d=value(k+(1<<h),a,n,b)-z
        check(z%(1<<h)==0 and v(d)==h,'secant')
        k+=((-(z>>h)*pow(d>>h,-1,m))%m)<<h
        check(k<1<<b and value(k,a,n,b)==0,('failed candidate',a,n,b))
        h=b
    return k


def carry(A,x):
    return A.bit_count()+(x-A).bit_count()-x.bit_count()


def ordinary(n,a,z,expect):
    """At manageable lengths check the ordinary sum order separately.
    Clear the product of the denominators in a forward recurrence.
    """
    A=(1<<n)-(1<<40)+a
    check(z<A,'ordinary gap')
    t=expect[0]
    N=t+n
    num,den,b=0,1,1
    for j in range(N+1):
        if j:b=b*(z+1-j)//j
        num=num*(A-j)+b*(-2)**j*den
        den*=A-j
    fee=v(num)-v(den)
    d=v(A)+carry(z,A-1)
    check((fee,fee+d)==expect,('ordinary',a,n,z,fee,d))


def group(a,top,prior):
    begin=ONSET[a]
    width=top+EXTRA
    # A positive length beyond the last bit needed in any block.
    Y=solve(a,width+80,width)
    def calibration(n,length):
        k=solve(a,n,n+length)
        w=solve(a,n+1,n+length)
        check((w-k)%(1<<n)==0,'adjacent low bits')
        return ((w-k)>>n)%(1<<length)
    T=calibration(40,14)
    U=calibration(64,EXTRA)
    check(T==EVEN[a] and U%16384==T and (1-T)%16384==ODD[a],'shift')
    delays=[]
    long=[]
    bills=[]
    controls=[]
    extreme=set()
    for n in range(begin,top+1):
        gate=T if n<64 else U
        digits=14 if n<64 else EXTRA
        z=((Y>>n)+gate)%(1<<digits)
        check(z!=0,('needs more digits',a,n,digits))
        t=v(z)+1
        E=n+t
        delays.append(t)
        A=(1<<n)-(1<<40)+a
        x=(Y%(1<<n))+(1<<(E-1))
        y=(A-1-x)%(1<<E)
        check(x>=A and y>=A and x%(1<<(E-1))<A and y%(1<<(E-1))<A,'first')
        borrows=BASE_COST[a]+E-begin
        check(carry(A,x)==borrows==carry(A,y),'borrows')
        bills.append((A+borrows)%2)
        if n<=101:
            record=prior[(a,n)]
            check(record['A']==A and [side['ticket'] for side in record['sides']]==[x,y],'earlier inputs')
            check(all(s['bits']==E and s['C']==A+borrows for s in record['sides']),'earlier prices')
        if t>=11:long.append([n,t])
        if n in [begin,83,166,210,211,212,213,214,215,255] and n<=300:
            check(value(x,a,n,E)==value(y,a,n,E)==0,'direct input')
            low=[x%(1<<n),y%(1<<n)]
            check(sum(low)==A-1,'complement')
            expected=(E-3,E+begin-4-BASE_COST[a])
            for b in low:ordinary(n,a,b,expected)
            controls.append(dict(n=n,wait=t,extra=borrows,even=str(x),odd=str(y),
                                 ordinary=[str(b) for b in low],order=expected[1]))
    for i,(n,t) in enumerate(long):
        if t>=15 or t==max(delays) or n in (166,255,746):extreme.add(n)
    # One full finite moment check at each new maximum and named example.
    for n in sorted(extreme):
        E=n+delays[n-begin]
        x=(Y%(1<<n))+(1<<(E-1))
        check(value(x,a,n,E)==0,('direct maximum',a,n))
    hard=[n for n,t in long if t>=12]
    check(all(y-x>=11 for x,y in zip(hard,hard[1:])),'spacing')
    runs=[]
    for i,b in enumerate(bills):
        if not runs or runs[-1][2]!=b:runs.append([begin+i,1,b])
        else:runs[-1][1]+=1
    if a==650:
        check(max(t for _,t,_ in runs)==5 and [210,5,1] in runs,'six')
    return dict(a=a,start=begin,through=top,shift14=T,shift32=U,streamHex=format(Y,'x'),
        histogram={str(k):v for k,v in sorted(Counter(delays).items())},
        maximum=max(delays),long=long,direct=sorted(extreme),
        longestParityRun=max(t for _,t,_ in runs),controls=controls)


def run(top):
    prior={(q['a'],q['n']):q for q in json.loads(PRIOR.read_bytes())['rows']}
    tables=[]
    for a in BASES:
        g=group(a,top,prior)
        print(a,g['maximum'],g['longestParityRun'],len(g['long']),g['direct'],flush=True)
        tables.append(g)
    return dict(scope='Finite tests for n from onset through the displayed cutoff. Upper bound on waits remains open.',
      total=sum(top+1-g['start'] for g in tables),tables=tables,
      sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest()
              for f in [HERE,PRIOR]})


if __name__=='__main__':
    args=sys.argv[1:]
    check(args in ([],['--short'],['--record'],['--probe']),'arguments')
    result=run(512 if args==['--short'] else MAXIMUM)
    check(result==json.loads(json.dumps(result)),'JSON shape')
    if args==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(result,indent=2)+'\n')
    elif not args:check(result==json.loads(OUT.read_bytes()),'record changed')
    print('Verified',result['total'],'delays')
