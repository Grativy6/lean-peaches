"""Finite checks from the original sum. Does not rely on the polynomial certificates."""
from math import gcd,comb,isqrt,lcm,prod
from pathlib import Path
from itertools import product
import json,re
root=Path(__file__).resolve().parent
def require(ok,why):
    if not ok:raise ValueError(why)
def stash(name,values):
    raw=(json.dumps(values,indent=1)+'\n').encode()
    f=root/name
    if not f.is_file():
        with f.open("xb") as out:out.write(raw)
    require(f.read_bytes()==raw,name)
def S(n):
    return sum(comb(n,j) for j in range(17))
def odd(n):
    require(n>0,n)
    return n//(n&-n)
def mark(n):
    return odd(n)%8 in (3,5)

js=[-1,*range(0,17,2)]
L=lcm(*range(1,17))
D=2*lcm(*range(1,9))
mod=6435
def dots(n,fn):
    return sum(int(mark(fn(n-j)))<<(9-i) for i,j in enumerate(js))

def shapes():
    # Recompute each compatible ending by lifting one binary digit at a time.
    seeds=[]
    for i in range(16):
        n=i
        for level in range(33):
            choices=[x for x in (n,n+(16<<level)) if S(x)%(2<<level)==0]
            require(len(choices)==1,(i,level))
            n=choices[0]
        require(n%16==i and n>=34 and S(n)%(2**33)==0,n)
        seeds.append(n)
    words=[dots(n,lambda x:x) for n in seeds]
    require(len(set(words))==15 and words[7]==words[15]==204,"tie")
    good=[m for m in range(1024) if len({w&m for w in words})==15]
    best=[m for m in good if m.bit_count()==5]
    require(min(m.bit_count() for m in good)==5 and len(best)==14 and 964 in best,"five")
    print("PASS 16 seeds rebuilt, 15 words, 1024 masks, 14 optimal five-lamp selections")
    lists=[[] for _ in seeds]
    for r in range(mod):
        word=dots(r,lambda n:gcd(n,mod))
        for j,w in enumerate(words):
            if word==w:lists[j].append(r)
    require(sum(map(len,lists))==206 and len(set().union(*lists))==186 and lists[7]==lists[15],"profiles")
    print("PASS 102960 pairs of readings, 206 compatible pairs, 186 residues")
    return seeds,words,lists,best
def divs(n):
    return [d for d in range(1,n+1) if not n%d]
def screen(seeds,lists):
    first=set();last={}
    def agrees(n,c):
        return (n&-n)==(c&-c) and mark(c)==mark(n)
    for c,d in product(divs(L),divs(D)):
        if gcd(c,d)>1 or (c+d)%2==0:continue
        v=gcd(c+1-d,S(d-1)-2)
        g=v//gcd(v,L**64)
        if g==1:continue
        for i,n in enumerate(seeds):
            if not agrees(n,c) or not agrees(n+1,d):continue
            first.add((c,d,i,g))
            for r in lists[i]:
                if gcd(c,mod)==gcd(r,mod) and gcd(d,mod)==gcd(r+1,mod):
                    last.setdefault((c,d,i,g),[]).append(r)
    expected={(1,2,1,0),(6,7,6,31),(9,10,9,17),(11,12,11,31),
              (14,15,14,8191),(15,16,15,5461),(77,2,13,19)}
    require(len(first)==50 and set(last)==expected and last[1,2,1,0]==[1],"pairs")
    print("PASS independent divisor sweep found 50 initial combinations, seven after the ten readings")
    return [[*k,r] for k,r in last.items()]
def square():
    result=[]
    for p,cs in [(17,[1,9]),(19,[1,77]),(31,[1,6,11]),(43,[1,15]),(127,[1,15])]:
        q=p*p
        factors=[431,9719,2099863] if p==43 else [2**p-1]
        require(prod(factors)==2**p-1,p)
        # This survey uses the supplied factorizations. Lean establishes their primality.
        vals=[prod(x for i,x in enumerate(factors) if (m>>i)&1) for m in range(1<<len(factors))]
        for c in cs:
            residues=[S(c*x%q)%q for x in vals]
            target=pow(2,p,q)
            require(target not in residues,(p,c))
            result.append(dict(p=p,c=c,target=target,mod=q,seen=residues))
    print("PASS second-digit tables for five bases and eleven factor choices")
    return result
def tables():
    plans=json.loads((root/'panels.json').read_bytes())
    counts={}
    for item in plans:
        p,A,L,i,q,d,z=[item[x] for x in ['p','A','L','i','q','d','z']]
        require(all(q%r for r in range(2,isqrt(q)+1)) and q>16,"modulus")
        require(pow(2,d,q)==1 and pow(p,A+i+L,d)==pow(p,A+i,d),(p,z))
        require(pow(2,p**(A+i),q)==z and pow(2,pow(p,A+i+L*40,d),q)==z,z)
        if q not in counts:
            # Column j starts at S_j(0)=1 and advances by the preceding old column.
            row=[1]*17
            counts[q]=[0]*q
            for n in range(q):
                v=row[16]
                counts[q][v]+=1
                if n<22 or n in (q-1,q//2):require(v==S(n)%q,n)
                for j in range(16,0,-1):row[j]=(row[j]+row[j-1])%q
        require(counts[q][z]==0,(q,z))
        item['used']=q-counts[q].count(0)
    require(len(plans)==20 and len({(r['q'],r['z']) for r in plans})==17,"certificates")
    for p in set(x['p'] for x in plans):
        t=[x for x in plans if x['p']==p]
        require({x['i'] for x in t}==set(range(t[0]['L'])) and
                len({(x['A'],x['L']) for x in t})==1,p)
    print("PASS full direct Pascal sweeps for",len(counts),"moduli,",sum(counts),"rows, 20 classes, 17 distinct missing remainders")
    return plans

if __name__=="__main__":
    seeds,words,lists,best=shapes()
    pairs=screen(seeds,lists)
    second=square()
    plans=tables()
    require(S(33)==2**32 and 33%3==0 and 205920==32*6435,'control')
    stash('cells.json',dict(seeds=seeds,words=words,lists=lists,best=best,pairs=pairs,second=second,plans=plans))
