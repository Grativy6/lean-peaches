"""Second implementation for checking the odd-limit tree. Python 3.11+, no imports outside the standard library."""
from math import comb, lcm, prod, factorial
from pathlib import Path
import sys, json, argparse, ast
ROOT=Path(__file__).resolve().parent

def require(ok,note):
    if not ok: raise ValueError(note)

def bound(k):
    odds=range(1,k+1,2)
    L=lcm(*odds)
    # Evaluate the weighted numerator with the unreduced product.
    D=prod(odds)
    H=sum(D//j for j in odds)
    return L*(H&-H)*(1<<((k-1).bit_length()-1))

def polynomial(k):
    # Integer coefficients about zero, without the starting translation used in Lean.
    a=[1];t=[1]
    for j in range(k):
        t=[x-j*y for x,y in zip([0]+t,t+[0])]
        a=[(j+1)*x+y for x,y in zip(a+[0],t)]
    return a

def value(a,x):
    y=0
    for z in a[::-1]:y=y*x+z
    return y

def cut(a):
    # Synthetic translation X -> X+1, then X -> 2X.
    t=a.copy()
    for i in range(len(t)-1,0,-1):
        for j in range(i-1,len(t)-1):t[j]+=t[j+1]
    return [x<<j for j,x in enumerate(t)]

def bits(x):
    return (x&-x).bit_length()-1 if x else 10**9

def scan(k):
    D=bound(k)
    lo=2*k+2
    depth=D.bit_length()
    hi=lo+(1<<depth)
    fact=factorial(k)
    target=2*k+1+bits(fact)
    a=polynomial(k)
    for n in [0,k,2*k+1,lo]:
        require(value(a,n)==fact*sum(comb(n,j) for j in range(k+1)), (k,n))
    stack=[(0,1,a,target)]
    visited=0; survivors=[]
    while stack:
        r,m,p,t=stack.pop()
        visited+=1
        if r>=hi or r+((hi-1-r)//m)*m<lo:continue
        mod=1<<t
        p=[x%mod for x in p]
        while p and p[-1]==0:p.pop()
        if not p:
            start=r+max(0,(lo-r+m-1)//m)*m
            survivors.extend(range(start,hi,m))
            continue
        if r+m>=hi:
            if p[0]==0:survivors.append(r)
            continue
        # Divide all coefficients and the modulus by the common power of two.
        # If the constant is then odd and all other terms even, prune.
        shift=min(map(bits,p))
        t-=shift
        p=[x>>shift for x in p]
        if p[0]&1 and all(x%2==0 for x in p[1:]):continue
        stack.append((r,2*m,[x<<j for j,x in enumerate(p)],t))
        stack.append((r+m,2*m,cut(p),t))
    hits=[]
    for n in sorted(survivors):
        total=sum(comb(n+1,j) for j in range(1,k+1,2))
        require(lo<=n<hi and total%(1<<(2*k+1))==0,(k,n))
        if total.bit_count()==1:
            require(D%(n+1)==0,(k,n))
            hits.append(n)
    if k<=13:
        direct=[n for n in range(lo,hi) if sum(comb(n,j) for j in range(k+1))%(1<<(2*k+1))==0]
        require(direct==sorted(survivors),("direct",k))
    return dict(k=k,depth=depth,bound=str(D),visits=visited,
                candidates=list(map(str,sorted(survivors))),later=list(map(str,hits)))

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true',help='Write a new arithmetic record')
    cli.add_argument('--lean',type=Path,help='Compare the separate Lean evaluation')
    a=cli.parse_args()
    rows=[]
    for k in range(3,258,2):
        r=scan(k)
        rows.append(r)
        if r['later'] or k%32==1:print(k,r['depth'],r['visits'],r['later'],flush=True)
    path=ROOT/'observations.json'
    if a.write:
        with path.open('x',encoding='utf-8') as f:json.dump(rows,f,indent=2);f.write('\n')
    require(json.loads(path.read_bytes())==rows,'reference')
    print('PASS',len(rows),'odd allowances,',sum(x['visits']for x in rows),'visited nodes,',
          sum(len(x['candidates'])for x in rows),'survivors before the power test')
    if a.lean:
        lines=a.lean.read_text().strip().splitlines()
        require(len(lines)==len(rows),'unexpected Lean rows')
        for line,r in zip(lines,rows):
            k,b,n,h=line.split(' ',3)
            require((int(k),int(b),int(n),list(map(str,ast.literal_eval(h))))==
                    (r['k'],r['depth'],len(r['candidates']),r['later']),('Lean mismatch',r['k']))
        print('PASS independent checks of depths, survivor counts and later hits')
if __name__=='__main__':main()
