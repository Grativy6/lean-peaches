"""Direct arithmetic for the reader. These checks have finite ranges."""
from math import comb, prod, isqrt
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent

def need(ok,where):
    if not ok:raise ValueError(where)

def S(k,n):
    return sum(comb(n,i) for i in range(k+1))

def direct_clocks():
    # Independent construction. Ask for an actual common exponent through a full period.
    pairs={(pow(2,e,17),pow(2,e,19)) for e in range(72)}
    missing=[]
    for n in range(323):
        v=S(16,n)
        hidden=(v%17,v%19) not in pairs
        r=n%19
        need(hidden==((n%17-(r if r<17 else 8 if r==17 else 0))%2!=0),('fold',n))
        if hidden:missing.append(n)
    need(len(missing)==160 and len(pairs)==72,'mask')
    rotations={tuple(sorted((r+j)%323 for r in missing)) for j in range(323)}
    need(len(rotations)==323,'period')
    return set(missing)

def factor_table():
    lim=800
    primes=[p for p in range(2,lim+1) if all(p%q for q in range(2,isqrt(p)+1))]
    cycles={p:next(i for i in range(1,p) if pow(2,i,p)==1) for p in primes[1:]}
    examined=0
    edges=0
    hits=[]
    for n in range(1,lim+1):
        v=1
        for k in range(1,min(80,n-1)+1):
            w=comb(n,k);v+=w
            b=v.bit_length()-1
            if v==1<<b and n!=2*k+1:hits.append([k,n])
            if k<16 or n<=3*k:continue
            need(b+n//k<n,('room',n,k))
            large=[p for p in primes if k<p<=n and w%p==0]
            need(all(n%p<k for p in large),('Lucas',n,k))
            for p in large:
                edges+=1
                need(v%p==pow(2,n%p,p),('value',n,k,p))
                need((v%p==pow(2,b,p))==((n-b-n//p)%cycles[p]==0),('return',n,k,p))
            examined+=1
    expected=sorted([[1,(1<<b)-1] for b in range(3,10)]+[[2,90],[3,23]])
    need(sorted(hits)==expected,'later hits')
    print('Direct runs 1 through',lim,'allowances 1 through 80. Later hits',hits)
    print(examined,'late tests and',edges,'large-prime readings')
    return [examined,edges]

def sample_blocked(missing):
    total=0
    for b in [1,2,3,4,7,11,16,17,32,42,64,128]:
        rows=[33+(j<<(b+4)) for j in range(323)]
        need(sum(n%323 in missing for n in rows)==160,('rejections',b))
        for n in rows:
            for z in [0,1,2,17,42,101]:
                need((S(16,n+z)-S(16,33+z))%(1<<b)==0,('address',b,n,z))
                total+=1
        if b in (17,42):print('At width',b,'first rejection',next(n for n in rows if n%323 in missing))
    print(total,'paired readings checked')

def check_scales():
    # Compare the scale constants without enumerating a giant Pascal row.
    bound=1
    for L in range(1,10001):
        need(2*L**20<=11**20*2**L,('short',L))
        if L>=512:need(2*(4*29)**20*L**40<=2**L,('long',L))
        bound=max(bound, L**20/(2**(L-1)))
    print('Maximum of L^20 / 2^(L-1) through 10,000, raised to 1/20',bound**.05)
    p=[2,3,5,7,11,13,17,19,23,29,31]
    high=[6,4,2,2,1,1,1,1,1,1,1]
    witness=prod(x**y for x,y in zip(p,high))
    count=prod(y+1 for y in high)
    need(28**5*witness<count**5<=29**5*witness,'twenty nine')
    print('Exact integer constant for the fifth-power divisor comparison',witness,count)
    n=1090
    v=S(16,n)
    need(v%(1<<12)==1<<11 and n%17==2 and n%19==7,'1090')
    return [str(witness),count]

if __name__=='__main__':
    missing=direct_clocks()
    sample_blocked(missing)
    stats=factor_table()
    witness=check_scales()
    data={'blocked':sorted(missing),'survey':stats,'witness':witness}
    path=ROOT/'cells.json'
    out=json.dumps(data,indent=2)+'\n'
    if not path.exists():
        with path.open('xb') as f:f.write(out.encode())
    need(path.read_bytes()==out.encode(),'display data changed')
    print('PASS 160 rejections, 163 compatible rows and 323 distinct rotations')
