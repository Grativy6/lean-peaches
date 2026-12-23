"""Finite checks from the original sum and the Pascal recurrence. Rebuild figure data."""
from math import gcd,lcm,comb,isqrt
from itertools import product
from collections import defaultdict
from pathlib import Path
import json
L=720720;D=1680;M=6435
root=Path(__file__).resolve().parent
def need(ok,label):
    if not ok:raise ValueError(label)
def S(n,k=16):return sum(comb(n,j) for j in range(k+1))
def seeds37():
    out=[]
    for s in range(16):
        n=s
        for i in range(33):
            c=[a for a in (n,n+(16<<i)) if S(a)%(2<<i)==0]
            need(len(c)==1,(s,i));n=c[0]
        out.append(n)
    return out
seeds=seeds37()
def divs(n):
    out=[1];j=2
    while j*j<=n:
        orig=out[:];p=1
        while n%j==0:
            n//=j;p*=j
            out+=[v*p for v in orig]
        j+=1
    if n>1:out+=[v*n for v in out]
    return sorted(out)
def odd(n):return n//(n&-n)
def mark(n):return odd(n)%8 in (3,5)
def signs(a):
    js=[-1,*range(0,17,2)] if a%2 else list(range(1,16,2))
    def word(n,fn):return sum(mark(fn(n-j))<<i for i,j in enumerate(js))
    signed=defaultdict(list)
    for i,n in enumerate(seeds):
        w=word(n,lambda x:x);signed[w].append(i)
    buckets=defaultdict(list)
    for r in range(M):
        w=word(r,lambda x:gcd(x,M))
        for s in signed[w]:
            buckets[s,gcd(r,M),gcd(r+1,M)].append(r)
    return buckets

def prices():
    # Start from every divisor pair and exact valuations, independently of the Lean tables.
    def scan(a):
        z=2**a-1
        board=signs(a)
        out=[]
        for d in divs(D*z):
            value=S(d-1)-2**a
            for c in divs(L*z):
                if gcd(c,d)>1:continue
                g=gcd(c+1-d,value)
                g//=gcd(g,L**64)
                if g==1:continue
                for s,n in enumerate(seeds):
                    if n&-n!=c&-c or (n+1)&-(n+1)!=d&-d:continue
                    good=board.get((s,gcd(c,M),gcd(d,M)))
                    if good:out.append([s,c,d,g,good])
        return sorted(out)
    tables=[scan(2),scan(3)]
    need(list(map(len,tables))==[17,4],"pairs")
    for a,tbl in enumerate(tables,2):
        for s,c,d,g,rs in tbl:
            if not g:
                need(c==a and d==a+1 and
                  ((a==2 and s in (2,10) and rs==[2]) or
                  (a==3 and s==3 and rs==[3,6033])),(s,c,d,g))
    print("PASS 17 double and 4 triple cases, including three continuing records")
    return tables
def profiles():
    cards=[]
    for a in [*range(1,17),32]:
        c=a if a<32 else 33
        records=[]
        for (s,u,v),rs in signs(a).items():
            if (u,v,gcd(s,16),gcd(s+1,16))!=(gcd(c,M),gcd(c+1,M),gcd(c,16),gcd(c+1,16)):continue
            records.append([s,rs])
        g=gcd(M,*[r-c for s,rs in records for r in rs])
        need(records and all(s%8==c%8 for s,rs in records) and g%15==0,(a,g))
        if a<32:
            need(g==(6435 if a in (1,2,12,13) else 495 if a in (10,11) else 15 if a in (6,7) else 45),g)
            if a%2 or a%8==0:need([s for s,rs in records]==[a%16],"unique")
        else:need(records==[[1,[33]]],"old")
        x=L*(2**a-1)
        edge=isqrt(x)
        need(edge**2<=x<(edge+1)**2,"square")
        cards.append(dict(a=a,c=c,g=g,table=sorted(records),cap=str(x),edge=edge,bound=str(max(S(edge),x+1,16))))
    print("PASS 16 saturated multipliers, cofactor 32, odd-modulus guarantees and exact square-root thresholds")
    return cards
def readings():
    values=[seeds[i] for i in [1,2,3,10]]
    fixed=lambda x,i,j: (x>>i&1,x>>j&1)
    adaptive=lambda x:fixed(x,0,1 if x%2 else 3)
    pairs=[(i,j) for i in range(11) for j in range(i,11)
           if len({fixed(x,i,j) for x in values})==4]
    need(pairs==[(0,10)] and len(set(map(adaptive,values)))==4,'probes')
    need(values[0]-33==2**36,'first')
    need(len({(x&1,x>>10&1,x>>36&1) for x in [33,*values]})==5,'three')
    print("PASS all 66 fixed pairs with repetition, adaptive paths and the extra bit at position 37")
    return values
def clocks(tables):
    classes=json.loads((root/'classes.json').read_bytes())
    required={2:set(),3:set()}
    for a,table in enumerate(tables,2):
        required[a].update(p for p in (2,3,5,7,11,13) if p!=a)
        for s,c,d,g,rs in table:
            if g:required[a].update(p for p in divs(g) if p>16 and len(divs(p))==2)
        need(required[a]=={t["p"] for t in classes if t["a"]==a},"all excluded bases")
    mods=sorted({t['q'] for t in classes})
    for t in classes:
        a,p,e,T,i,q,d,z=[t[x] for x in ['a','p','start','T','i','q','d','z']]
        need(a*p**(e-1)<16775000 and e>0,"start")
        need(pow(2,d,q)==1 and (a*p**(e+i)*(p**T-1))%d==0,"period")
        need(pow(2,a*p**(e+i),q)==z==pow(2,a*pow(p,e+i+200*T,q-1),q),"residue")
        need({u['i'] for u in classes if p==u['p'] and a==u['a']}==set(range(T)),"full cover")
    print("PASS 26 prime families, 28 correct targets",flush=True)
    for q in mods:
        subset=[t for t in classes if t['q']==q]
        need(all(q%r for r in range(2,isqrt(q)+1)),"prime")
        targets={t['z'] for t in subset}
        h={z:[0,None] for z in {(z+i)%q for z in targets for i in range(-3,4)}}
        row=[1]*17
        for n in range(q):
            v=row[16]
            if v in h:
                if h[v][0]==0:h[v][1]=n
                h[v][0]+=1
            if n<21 or n==q//2 or n==q-1:need(v==S(n)%q,(n,q))
            for j in range(16,0,-1):row[j]=(row[j]+row[j-1])%q
        for t in subset:
            need(h[t['z']][0]==0,("target occurred",q))
            t["neighbors"]=[h[(t["z"]+i)%q] for i in range(-3,4)]
    print("PASS",sum(mods),"direct Pascal rows across",len(mods),"prime moduli, no target hit")
    return classes

if __name__=='__main__':
    # Control the first row, a genuine descent and a local false positive.
    need(S(33)==2**(2**5)==2**(2*2**4),"33 double label")
    need(S(32767,1)==2**15 and S(7,1)==2**3 and 32767%7==0,"descent")
    need(S(7,2)%3==8%3 and S(3,2)<8<S(4,2) and S(31,2)<512<S(32,2),"open")
    need(S(23,3)==2**11 and S(90,2)==2**12,"earlier exceptions")
    vals=readings()
    tables=prices()
    result=dict(rows=vals,tables=tables,profiles=profiles(),classes=clocks(tables))
    raw=(json.dumps(result,indent=1)+"\n").encode()
    f=root/'cells.json'
    if not f.is_file():
        with f.open('xb') as file:file.write(raw)
    need(f.read_bytes()==raw,"changed data")
