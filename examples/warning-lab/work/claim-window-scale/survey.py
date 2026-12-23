"""Independent product expansion and rational square fit. Python standard library only."""
from fractions import Fraction as Q
from math import factorial,comb,gcd,lcm
from pathlib import Path
from json import dumps, loads
from argparse import ArgumentParser

def v2(n):
    if n==0:raise ArithmeticError('no valuation at zero')
    return (n&-n).bit_length()-1

def ceil_log(n):return (max(n,1)-1).bit_length()


def prod(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def eval_at(p,x):
    v=0
    for a in p:v=v*x+a
    return v

def need(ok):
    if not ok:raise ValueError("coefficient control failed")

def row(m):
    k=2*m
    scale=4**m
    p=[0]*(k+1)
    falling=[1]
    for i in range(k+1):
        factor=2**(k-i)*(factorial(k)//factorial(i))
        for j,v in enumerate(falling):p[k-i+j]+=v*factor
        falling=prod(falling,[1,k-3-2*i])
    h=[Q(1)]
    for j in range(1,m+1):
        h.append((Q(p[j])-sum(h[t]*h[j-t] for t in range(1,j)))/2)
    need(all((a*scale).denominator==1 for a in h))
    hh=[int(scale*v) for v in h]
    denom=lcm(*(v.denominator for v in h))
    need(denom==(1 if m%2==0 else 1<<v2(factorial(m))))
    need(all((h[i]*factorial(i)).denominator==1 for i in range(m+1)))
    if m%2:
        need(all(int(h[i]*factorial(i))%2==int(i%2==0) for i in range(m+1)))
    else:
        f=[1]
        for i in range(m):f=prod(f,[1,k-3-2*i])
        need(all((int(a)-b)%2==0 for a,b in zip(h,f)))
    v=[eval_at(hh,2*i-k+3) for i in range(m+1)]
    G=gcd(*v)
    credit=v2(G)
    residue=1<<credit
    full=all(x%(2*residue)==residue for x in v)
    if m%2:need(full and credit==k-v2(factorial(m)))
    else:need(credit>=k+1)
    u=m>>v2(m)
    predicted=4*m-3*u+m.bit_count()
    # A possible stronger formula. Do not depend on its truth.
    r=[a*scale**2-b for a,b in zip(p,prod(hh,hh))]
    j=next(i for i,t in enumerate(r) if t)
    need(m<j<=k)
    a=ceil_log((7*abs(r[j])+5*scale-1)//(5*scale))
    H=sum(map(abs,hh));A=sum(map(abs,r))
    vmin=max(ceil_log(6*H+7*A+k),ceil_log(k*k),a)
    for n in [m+1,k+1,2*k+1,3*m+137]:
        x=2*n-k+3
        y=eval_at(hh,x)
        need(y%G==0 and (not full or y%(2*residue)==residue))
        need(y**2+eval_at(r,x)==scale**2*2**k*factorial(k)*sum(comb(n,i) for i in range(k+1)))
    tests=[]
    if m<=32:
        for i,x in enumerate(v):
            tests.append([str(x),v2(x) if x else None])
    return dict(k=k,m=m,old=k,need=v2(denom),credit=credit,uniform=full,guess=predicted,
                depth=j-m,price=a,minV=vmin,sign=int(r[j]<0),G=str(G),samples=tests)

def run():
    p=ArgumentParser()
    p.add_argument('--save',type=Path)
    p.add_argument('--up-to',type=int,default=32,help='largest half-allowance, at least 10')
    opts=p.parse_args()
    if opts.up_to<10:raise ValueError("Include controls")
    rows=[row(m) for m in range(1,opts.up_to+1)]
    need([x['credit'] for x in rows[7:10]]==[30,11,27])
    need([x['price'] for x in rows[8:10]]==[68,77])
    for r,w,lower,e in [(rows[8],3728263,33554375,67108752),(rows[9],3355438,33554382,67108766)]:
        t=2**25-r['price']+r['credit']
        need(r['depth']==1 and r['sign']==1 and t==lower and 2*(t+1)==e)
        need(w*r['m']<=t<(w+1)*r['m'])
        print('k',r['k'],'divisor',r['G'],'suffix',t,'same-parity gap',e,'window',w)
    data=rows[:32]
    file=Path(__file__).resolve().with_name('measurements.json')
    if opts.save:
        with opts.save.open('x',encoding='utf8') as f:f.write(dumps(data,separators=(',',':'))+'\n')
    if file.exists():need(loads(file.read_bytes())==data)
    mismatches=[r['k'] for r in rows if r['credit']!=r['guess'] or not r['uniform']]
    print('PASS',len(rows),'rational fits and exact grid tests, through k =',2*opts.up_to)
    print('Conjectured grid order or uniformity mismatches:',mismatches)

if __name__=='__main__':run()
