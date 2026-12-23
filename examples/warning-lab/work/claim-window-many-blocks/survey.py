"""Candidate generator only. Lean will check the list without trusting the search."""
from math import factorial,lcm,prod,comb
from pathlib import Path
import json,sys
from collections import Counter
def depth(a):
    if not a:raise ArithmeticError('zero')
    return (a&-a).bit_length()-1

def amount(n,k):
    term=s=1
    for j in range(1,k+1):
        term=term*(n-j+1)//j
        s+=term
    return s

def strips(k):
    leaves=[]
    def visit(a,q):
        vals=[]
        flat=rate=True
        for j in range(k+1):
            A=amount(a+q*j,k)
            vals.append(A)
            if not j:
                v=depth(A);continue
            if j==1:m=depth(A-vals[0])
            flat=flat and depth(A)==v
            g=j.bit_length()-1
            rate=rate and depth(A-vals[j-(1<<g)])==m+g
            if not flat and not rate:break
        if flat:return
        if rate:leaves.append((a,q,m));return
        if q>2**24:raise ArithmeticError('long search')
        visit(a,q*2)
        visit(a+q,q*2)
    visit(0,1)
    return leaves

def search(k,b):
    f=factorial(k);w=depth(f)
    def scaled(n):
        c=s=1;mask=(1<<(b+w))-1
        for j in range(1,k+1):
            c=c*(n-j+1)&mask
            s=(s*j+c)&mask
        return s
    rows=[]
    for a,q,m in strips(k):
        if scaled(a)%(1<<(w+m)):continue
        for step in range(b-m):
            if scaled(a) >> (w+m+step)&1:
                a+=q<<step
        if scaled(a):raise ArithmeticError((k,a,q,m))
        rows.append(a)
    return sorted(rows)

def need(ok,why):
    if not ok:raise ArithmeticError(why)

def price(x,rows):
    return sum(depth(x-y) for y in rows if x!=y)

def panel(k,rows):
    f=depth(factorial(k))
    cost=[price(x,rows) for x in rows]
    v=max(cost)
    q=2*k+f-v
    pair=len(rows)==k-2
    if pair:q-=16
    bound=2*lcm(*range(1,k+1))
    need(len(rows)==len(set(rows)) and len(rows) in (k,k-2),k)
    need(all(amount(x,k)%(1<<(2*k))==0 for x in rows),("low count",k))
    need(bound<=1<<q and [x%(1<<q) for x in rows if x%(1<<q)<bound]==[2*k+1],("winner",k))
    return dict(k=k,found=len(rows),v=v,f=f,q=q,ceiling=str(bound),cost=cost,
                addresses=[hex(x) for x in rows] if k in (91,123,137) else [])

def transfers():
    # These are direct binomial sums, independent of the proof of the uniform law.
    rows=[]
    for d in range(1,18):
        k=8*d+1;g=(max(1,d-1)).bit_length()-1;W=2<<(g)
        for i in range(1,d+1,2):
            v=depth(d*comb(d-1,i-1))
            Z=[amount(8*(i+W*j)-1,k) for j in range(17)]
            extra=[]
            for j in range(16):
                x=i+W*j;y=x+W
                measured=depth(y*Z[j]-x*Z[j+1])
                extra.append(measured-(3+g+1-v))
            need((all(z==0 for z in extra) if d<17 or i not in (1,17)
                  else all(z>0 for z in extra)),(d,i))
            rows.append([d,i,W,v,extra])
    return rows

def produce():
    result=[]
    for k in range(13,138,2):
        if k in (27,29):continue
        result.append(panel(k,search(k,2*k)))
    need([r['k'] for r in result if r['found']!=r['k']]==[91,123],"short list")
    need(max(result[-1]["cost"])==135 and result[-1]["q"]==273,"137")
    table=transfers()
    return dict(groups=result,classes=table)

if __name__=="__main__":
    data=produce()
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cells.json")
    raw=(json.dumps(data,separators=(',',':'))+'\n').encode()
    if not path.exists():
        with path.open('xb') as f:f.write(raw)
    need(path.read_bytes()==raw,'changed case')
    z=data["groups"]
    print("PASS",len(z),"allowances,",sum(t['found'] for t in z),"witnesses,",len(data['classes'])*16,"comparison pairs")
    for p in z[-24:]:
        if p['k'] in (91,123,137):print(p['k'],p['found'],p['v'],p['f'],p['q'])
