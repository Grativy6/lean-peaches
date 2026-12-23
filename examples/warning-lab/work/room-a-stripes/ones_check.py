"""Independently lift the 19-bit inputs, test the price shortcut, and
verify the small addresses with translated polynomial products. At the
large addresses no full input word or root count is computed.
"""
from hashlib import sha256
from math import comb,lcm
from pathlib import Path
import json,sys
import local,parity_check,run_family,run_rows

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/'receipt-archives/2026-12-22-room-a-stripes'
SAVE=ROOT/'ones-replay.json'
PRIOR=ROOT/'frequency-verified/frequency.json'
BASES=(138,394,650)
EARLY={394:[(443,10,9),(462,11,9),(974,11,9),(1486,12,10)],650:[(2638,12,10)]}
SEEDS={138:(518222,6203),394:(122318,402363),650:(234062,290875)}
WIDTHS={138:(76,74),394:(199,200),650:(331,329)}
SPECIAL={138:(5168356649038,43,1099511627920),394:(1697084726734,41,1099511628170),
         650:(2358490927694,42,1099511628432)}


def check(ok,reason):
    if not ok:raise ArithmeticError(reason)


def read27(a,bit):
    # Clear the 27 rational summands by an LCM. Lean uses products.
    den=lcm(*range(a-26,a+1))
    z=bit
    def order(k,i):
        num=sum((den//(a-j))**i*(-2)**j*comb(k,j) for j in range(27))
        return run_rows.v(num)-i*run_rows.v(den)
    for e in range(1,19):
        if order(z,1)<e-1:z+=1<<e
    check(z==SEEDS[a][bit] and order(z,1)>=17,'base')
    beta=order(z,2)
    check(beta==(-2 if bit else (2 if a==138 else -1)),'second moment')
    return z,beta


def lift(A,b,upto):
    # Work modulo a single target power. Index a in the retained
    # portion can cost exactly 40 bits. Every omitted summand is high
    # by the denominator bounds in PreservedDigits.lean.
    bits=upto+40
    check(bits<A and bits<1<<40,'test cutoff reached address')
    coeff=run_family.factors(A,bits-1,40,bits)
    k=b
    for e in range(19,upto):
        value=run_family.read(k,coeff,bits)
        check(value%(1<<(e+38))==0,('insufficient',A,k,e))
        if value>>(e+38)&1:k+=1<<e
    check(run_family.read(k,coeff,bits)%(1<<(upto+38))==0,'lift')
    return k


def price(A,k):
    check(k>=A,'short word below address')
    return A+A.bit_count()+(k-A).bit_count()-k.bit_count()


def degree(k,census,A,D):
    _,cut,tag=census.degree(A,D)
    check(cut<=k and cut<1<<D,'cutoff')
    factors=parity_check.factors(A,D,cut)
    values=parity_check.normalized(k,factors,cut)
    index=max(i for i,y in enumerate(values) if y)+1-sum(s==0 for _,s in factors)
    check(index==tag,('coefficient mismatch',k,A,D,index,tag))
    return index


def verify(A,D,k):
    reader=local.Census(k,A+32)
    u=degree(k,reader,A,D)
    l=degree(k,reader,A,D+1)
    r=degree(k,reader,A+(1<<D),D+1)
    parity_check.binomial.cache_clear()
    return [u,l,r]


def small_case(a,meta):
    D,W=meta['D'],meta['W']
    k=lift(a,meta['b'],W)
    check(price(a,k)==meta['C'],'borrow')
    records=[]
    for j in range(4):
        x=k+(j<<W)
        branch=verify(a,D,x)
        check(branch in ([2,0,1],[2,0,3]),'seed')
        records.append(dict(k=x,indices=branch))
    passing=[v['k'] for v in records if v['indices'][-1]==3]
    check(len(passing)==int(meta['transfer']),('exception',a,passing))
    z=passing[0] if passing else k
    upper=z^(1<<(meta['need']-1))
    low,high=verify(a,D,z),verify(a,D,upper)
    costs=[1+u-l-r for u,l,r in [low,high]]
    check(sorted(costs)==[0,2],('sharp width',a,costs))
    return dict(seed=k,cases=records,flip=[z,upper],flipLoss=costs)


def side(a,n,bit,known):
    A=(1<<n)-(1<<40)+a
    b,beta=known
    # This 20-bit allowance is finite-test headroom. The symbolic
    # proof uses a different, unconditional upper bound.
    probe=lift(A,b,n+20)
    e=next(t for t in range(19,n+21) if probe%(1<<t)>=A)
    k=probe%(1<<e)
    C=price(A,k)
    check(C==price(A,probe),'earlier stop')
    D,r=divmod(C-beta,2)
    W=C+2-D
    check(e<W and n+5<W and n<D,'large enough')
    data=dict(b=b,beta=beta,ticket=k,bits=e,C=C,D=D,W=W,need=W+2*(1-r),
              transfer=r==0,shared=n+beta+2)
    if n==40:
        check(data['need']==WIDTHS[a][bit],'minimum')
        data.update(small_case(a,data))
    if n==41 and not bit:check((k,e,C)==SPECIAL[a],('large example',a))
    return data,probe


def main():
    prior=json.loads(PRIOR.read_bytes())
    for a,rows in EARLY.items():
        check(sorted((x,e,d) for x,e,A,d in prior['losses'] if A==a)==sorted(rows),'older table')
        for x,e,d in rows:
            for k in (x,x+(27<<e)):
                u,l,r=verify(a,d,k)
                check(1+u-l-r==2,'early loss')
    result=[]
    for a in BASES:
        guards=[read27(a,b) for b in (0,1)]
        previous=[]
        for n in range(40,102):
            A=(1<<n)-(1<<40)+a
            rows,probes=zip(*(side(a,n,i,guards[i]) for i in (0,1)))
            rows=list(rows)
            left,right=rows
            check(left['C']==right['C'] and left['W']-right['W']==right['D']-left['D'],'reflection')
            check((sum(probes)+1-A)%(1<<(n+20))==0,'complementary digits')
            check((a==138)==(left['transfer']==right['transfer']),'roles')
            if n==40:
                check((left['seed']+right['seed']+1-A)%(1<<right['W'])==0,'whole words')
            for m,older in previous:
                for index,(v,w) in enumerate(zip(older,probes)):
                    check(run_rows.v(v-w)==m+guards[index][1]+2,('shared bits',a,m,n,index))
            previous.append((n,probes))
            result.append(dict(a=a,n=n,A=A,sides=rows))
    files=[HERE,PRIOR,Path(local.__file__),Path(run_family.__file__),Path(run_rows.__file__),
           Path(parity_check.__file__),Path(parity_check.parity.__file__)]
    return dict(scope='Three bases, n from 40 to 101. All lower words through n+20. Only n=40 has complete allowance words.',
        addressCount=len(result),pairChecks=6*len(previous)*(len(previous)-1)//2,
        maxExtra=max(v['bits']-q['n'] for q in result for v in q['sides']),
        early={str(k):[list(t) for t in rows] for k,rows in EARLY.items()},rows=result,
        sha256={str(f.relative_to(HERE.parents[2])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    report=main()
    check(report==json.loads(json.dumps(report)),'noncanonical JSON record')
    if sys.argv[1:]==['--record']:
        with SAVE.open('x') as out:out.write(json.dumps(report,separators=(',',':'))+'\n')
    elif sys.argv[1:]==[]:check(report==json.loads(SAVE.read_bytes()),'record mismatch')
    else:check(sys.argv[1:]==['--probe'],'arguments')
    print('Addresses',report['addressCount'],'word comparisons',report['pairChecks'],
          'extra bits needed in this range',report['maxExtra'])
    for q in report['rows']:
        if q['n']==40:
            print(q['a'],[(v['seed'],v['D'],v['W'],v['need'],v['flipLoss']) for v in q['sides']])
