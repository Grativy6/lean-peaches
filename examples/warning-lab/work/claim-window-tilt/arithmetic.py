"""Exact independent integer checks for the centered-polynomial study."""
import argparse,json
from pathlib import Path
from math import comb,factorial,gcd
from functools import reduce

ROOT=Path(__file__).resolve().parent
BANDS=[(16,16,1,[1,0],17,18,1701),(23,23,2,[1,0],3696,3697,80728),
       (16,8,1,[1,0,35],3360,3361,47312),
       (16,4,1,[1,0,70,6720,190393],5053440,5053441,53189133),
       (16,2,1,[1,0,140,13440,385686,11047680,284569900,5648791680,57444510641],
        -1483659018241,-1483659018240,52691639992343)]

def need(test,msg):
    if not test:raise ValueError(msg)

def evaluate(xs,x):
    acc=0
    for c in xs:acc=acc*x+c
    return acc

def legal(n,k):
    return sum(comb(n,i) for i in range(min(n,k)+1))

def scaled(n,k):
    return (1<<k)*factorial(k)*legal(n,k)

def centered(k):
    # Use S_k(n)=C(n+1,k)+S_(k-2)(n). The binomial term has
    # symmetric offsets. Translate the remaining polynomial by two.
    if not k:return [1]
    if k==1:return [1,0]
    f=[1]
    for j in range(k):
        a=k-1-2*j
        f=[u+a*v for u,v in zip(f+[0],[0]+f)]
    small=centered(k-2)
    for i,v in enumerate(small):
        deg=k-2-i
        for j in range(deg+1):
            f[k-j]+=4*k*(k-1)*v*comb(deg,j)*2**(deg-j)
    return f

def bracket(row,case):
    k,p,d,F,l,u,_=case
    x=2*row-k+3
    unit=x**d*evaluate(F,x)
    return 0<unit+l and (unit+l)**p < x**(p*d)*scaled(row,k)<(unit+u)**p

def word_checks(words):
    for j,w in enumerate(words):
        need(w['bits']==(1<<28)+64+31,"precision")
        need(w['maximum']==27+j and w['counts'][-2:]==[1,0],"longest")
        item=w["excerpts"][0];low=item["low"]-item['offset']
        raw=int(item['bits'],2)
        need(str(raw)==dict(w['probes'])[item['offset']],"sample")
        need(raw>>low&((1<<w['maximum'])-1)==(1<<w['maximum'])-1,"bits")
        need((raw>>(low-1))&1==0 and (raw>>(low+w['maximum']))&1==0,"adjacent bits")
        need(all(a>=b for a,b in zip(w['counts'],w['counts'][1:])),"window counts")
    print("PASS both 96-bit excerpts and recorded counts")

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--lean',type=Path,help='stdout from lean --run Peek.lean')
    args=cli.parse_args()
    words=json.loads((ROOT/'words.json').read_bytes())
    word_checks(words)
    if args.lean:
        expected=''.join(f"{j} length {w['bits']}\n"+''.join(
            f"{j} {n} {s}\n" for n,s in w['probes']) for j,w in enumerate(words))
        need(args.lean.read_text()==expected,"Lean and GMP disagree")
        print('PASS 20 sampled words and lengths matched Lean')
    for k in range(2,49):
        p=centered(k)
        need(p[:3]==[1,0,k*(k-1)*(23-k)//6],"first terms")
        if k>=3:need(p[3]==8*k*(k-1)*(k-2),"cubic term")
        if k<=23:need(min(p[1:])>=0,"positive coefficients")
        r=3 if k==23 else 2
        cut=4*(k+1)*(k*(3*k+5))**(r+1)
        for n in [0,k,2*k+1,3*k+4,100*k,cut,(1<<128)+k]:
            x=2*n-k+3
            exact=scaled(n,k)
            need(evaluate(p,x)==exact,("value",n,k))
            if x>=cut:
                corr=p[r]*x**(k-r)
                need(4*abs(exact-x**k-corr)<=x**(k-r),"tail")
                need((exact>x**k)==(k<=23),"direction")
    print('PASS 47 independent coefficient tables and 329 sample rows')
    for n in range(24,2500):
        x=2*n-21
        need((scaled(n,24)>x**24)==(n<=561),"row 562")
    for c in BANDS:
        k,p,d,F,l,u,N=c
        need(not bracket(N-1,c),("premature",c))
        for n in [N,N+1,N*2,N*3,N*100,10**200]:
            need(bracket(n,c),("bracket",c,n))
        if k==16:
            actual=reduce(gcd,[evaluate(F,1+2*i) for i in range(100)])
            need(actual=={16:1,8:4,4:64,2:114688}[p],"grid")
            need(all((evaluate(F,i)//actual)%2==1 for i in range(1,500,2)),"odd part")
    print("PASS 2476 positions at k=24, five two-sided cutoffs and four grid divisors")
    for j,b in [(2,12),(3,11),(16,32)]:need(legal({2:90,3:23,16:33}[j],j)==2**b,"control")
    for u in [8192,1048576,33554432,100000000]:
        for p,s in [(2,22),(4,15),(8,8),(16,3)]:
            w=(p*(u-s)-1)//16
            need(16*w < p*(u-s) <=16*(w+1),"window")
    print('PASS prior controls and 16 window endpoints')

if __name__=='__main__':main()
