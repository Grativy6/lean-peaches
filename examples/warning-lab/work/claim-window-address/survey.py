"""Independent product expansion and rational square fit. Python standard library only."""
from fractions import Fraction as Q
from math import factorial,comb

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
    if not ok:raise ValueError("arithmetic control failed")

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
    return hh
from collections import defaultdict
from pathlib import Path
import json,argparse,re

ROOT=Path(__file__).resolve().parent
def v2(x):
    need(x!=0)
    return (x&-x).bit_length()-1

def count(k,n):return sum(comb(n,i) for i in range(k+1))

def extend(k,res,d):
    jump=1<<(d+4)
    modulus=1<<(d+1)
    return sorted(y for x in res for y in (x,x+jump) if count(k,y)%modulus==0)

def guaranteed(k,L,d):
    if k==16:return 0 if L<6 else 1 if L<8 else max(L+3,d+4)
    if k==18:return L if L<5 else 7 if L<8 else max(L,d-2)
    if k==20:return 0 if L<7 else max(L+1,d-1)
    raise ValueError(k)

def inspect(k):
    m=k//2
    H=row(m)
    t=v2(eval_at(H,3-k))
    a=v2(m)
    L=7 if k==20 else 8
    minimum={16:7,18:11,20:6}[k]
    first={16:7,18:11,20:7}[k]
    s={16:7,18:6,20:5}[k]
    def see(n,p=L):
        z=eval_at(H,2*n-k+3)
        need(v2(z)==t)
        return (z>>(t+1))%(1<<p)
    def resolve(group,d):
        base=group[0]
        return min([4+d]+[v2(n-base) for n in group[1:]])
    found=[]
    for r in range(2**(4+s)):
        z=count(k,r)
        e=v2(count(k,r+2**(4+s))-z)-s
        if e<=s and z%2**(s+e)==0:found.append((see(r),r,e))
    source=(ROOT/('List%d.lean'%k)).read_text()
    triples=[tuple(map(int,match)) for match in re.findall(r'\((\d+),(\d+),(\d+)\)',source)]
    need(sorted(found)==triples and len(triples)==k)
    tags=sorted(w for w,_,_ in found)
    need(len(set(tags))==k)
    # Compare exact periods with ordinary counts, split each residue both ways.
    res=list(range(16))
    displays=[]
    for d in range(1,65):
        res=extend(k,res,d-1)
        if d<=8:
            need(res==[n for n in range(2**(4+d)) if count(k,n)%2**d==0])
        if d>=first:need(sorted(set(map(see,res)))==tags)
        if d<minimum:continue
        values=[(see(n),n) for n in res]
        cap=[]
        for j in range(L+1):
            sets=defaultdict(list)
            for w,n in values:sets[w%(1<<j)].append(n)
            c=min(resolve(group,d) for group in sets.values())
            need(c==guaranteed(k,j,d))
            cap.append(c)
        if d in (first,2*k,64):
            pair={16:[8,10],18:[37,933],20:[13,20]}[k]
            hot=[see(x) for x in pair]
            need(hot[0]!=hot[1] and (hot[0]-hot[1])%(2**(L-1))==0)
            need(all(w in tags for w in hot))
            for w,n in values:
                target=n+2**(d+4)
                total=count(k,target)
                need(total%2**d==0 and (total&(total-1))!=0 and see(target)==w)
            displays.append(dict(d=d,cap=cap,res=[[w,str(n)]for w,n in values],hot=hot))
            print('k',k,'d',d,'slots',len(res),'codes',len(tags),'profile',cap)
    # Every branch is tested on all its low addresses to 10 observed places.
    for b in range(1<<a):
        vals=[see((1<<a)*i+b,10) for i in range(1024)]
        need(sorted(vals)==list(range(1024)))
    return dict(k=k,a=a,t=t,L=L,first=first,minD=minimum,depths=displays)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--save',type=Path)
    args=cli.parse_args()
    records=[inspect(k) for k in [16,18,20]]
    if args.save:
        with args.save.open('x') as f:json.dump(records,f,separators=(',',':'));f.write('\n')
    public=ROOT/'addresses.json'
    if public.is_file():need(json.loads(public.read_bytes())==records)
    print('PASS direct counts through eight low zeros, all profiles and alphabets through depth 64, 11 branch permutations')
