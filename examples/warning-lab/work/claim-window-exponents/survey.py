"""Verify the records independently with Pascal's recurrence and an explicit list of survivors."""
from pathlib import Path
from math import comb,prod,lcm,gcd,isqrt
import json
root=Path(__file__).resolve().parent
want=[*range(17),32]
target=lcm(*range(1,33))
def need(ok,label):
    if not ok:raise ValueError(label)

def image(q):
    row=[1]*17
    data=set()
    for n in range(q):
        data.add(row[16])
        for j in range(16,0,-1):
            row[j]=(row[j]+row[j-1])%q
    return data

def table(q):
    return sum(comb(q,j) for j in range(17))

def check_primes(data):
    tables={}
    for g in data['gates']:
        q=g['q']
        need(q>16 and all(q%i for i in range(2,isqrt(q)+1)),q)
        rows=image(q)
        need(rows=={r for r in range(q) if int(g['image'],16)>>r&1},('image',q))
        d=g['d']; x=1
        allowed=set()
        for r in range(d):
            need(x!=1 or r==0,('short period',q))
            if x in rows:allowed.add(r)
            x=x*2%q
        need(x==1 and allowed=={r for r in range(d) if int(g['mask'],16)>>r&1},('powers',q))
        need(sum(1<<r for r in allowed)==int(g['mask'],16),'unknown exponents')
        need(len(rows)==g['size'] and len(allowed)==g['allowed'],'counts')
        tables[q]=(d,allowed)
    need(len(tables)==100,'number of primes')
    print('PASS',len(tables),'primes,',sum(tables),'Pascal rows,',sum(d for d,s in tables.values()),'exponent positions')
    return tables

def prune(m,live,tables,keys):
    stats=[]
    for q in keys:
        d,allowed=tables[q]
        need(m%d==0,(q,d,m))
        before=len(live)
        live=[e for e in live if e%d in allowed]
        stats.append([q,before,len(live)])
    need(live==want,('surviving exponents',live[:30]))
    return stats

def replay(data,tables):
    m=lcm(*range(1,17))
    plan=data['plan']
    first=prune(m,range(m),tables,plan['base'])
    print("PASS anchor",m,"remaining",want)
    path=[];new=0
    for f,keys in plan['stages']:
        live=[i*m+r for i in range(f) for r in want]
        new+=len(live)-len(want)
        steps=prune(m*f,live,tables,keys)
        path.append(dict(m=m,f=f,steps=steps))
        m*=f
        print('PASS multiply by',f,'new period',m,'still 18 cases')
    need(new==2178 and m==144403552893600==target,'coverage')
    need(m//16==9025222055850 and (m//16+10)//8==1128152756982,'size')
    print('PASS 2178 new positions, one period through 32, size bounds')
    return first,path

def prices():
    ps=[i for i in range(2,33) if all(i%j for j in range(2,i))]
    def contained(x):
        r={}
        for p in ps:
            while x%p==0:r[p]=r.get(p,0)+1;x//=p
        need(x==1,'factors')
        return r
    factors=contained(target)
    counts=[]
    for a in range(17,32):
        need(target%a==0 and [r for r in want if r%a==0]==[0],a)
        res=contained(target//a)
        need(len(res)>=10,(a,res));counts.append(len(res))
    need(counts[0]==10 and target//17==8494326640800,'seventeen')
    need(32*(target//32)==target and target//32>32,'cofactor')
    print('PASS distinct prime counts at 17 through 31',counts)
    return factors,counts

def decode():
    exp=[];power=[]
    for d in range(1,38):
        exp.append(len({x%d for x in want}))
        power.append(len({(1<<x)%d for x in want}))
    need(exp.index(18)+1==33 and power.index(18)+1==37,'prices')
    pos=[(1<<x)%37 for x in want]
    tags=[want[pos.index(table(i)%37)] if table(i)%37 in pos else None for i in range(37)]
    for n in range(6000):
        t=table(n)%37
        need(t==table(n%37)%37,'position')
        need(tags[n%37]==(want[pos.index(t)] if t in pos else None),n)
    need([i for i,r in enumerate(tags) if r==7]==[7,17,18],tags)
    need([i for i,r in enumerate(tags) if r==32]==[33,34],tags)
    print('PASS least shared and count modulus 37, least exponent modulus 33, 6000 row checks')
    return tags

def original_primes():
    # No primality oracle or pilot table in the reconstruction of the chosen rows.
    need(table(17)==2**17-1 and table(33)==2**32,'endpoints')
    need(all(table(i)==1<<i for i in range(17)),'saturated')
    need(table(34).bit_count()>1,'first miss')
    for m in [36,72,120,360]:
        # Concrete small instances of the general false-lead formula.
        for b in want:
            v=33 if b==32 else b
            n=v+((1<<m)-1)*(v+32*(50+(1<<b)+35))
            need(n%32==0 and n>2**b and table(n)%2==1,'false lead')
            need((n-v)%((1<<m)-1)==0,'copies')
    print('PASS 18 source rows, adjacent controls and 72 explicit false leads')

if __name__=='__main__':
    data=json.loads((root/'tables.json').read_bytes())
    tables=check_primes(data)
    first,path=replay(data,tables)
    factors,counts=prices()
    tags=decode()
    original_primes()
    values=dict(first=first,path=path,factors=factors,counts=counts,tags=tags,period=target,
                gates=[[g['q'],g['d'],g['mask']] for g in data['gates']])
    raw=(json.dumps(values,separators=(',',':'))+'\n').encode()
    p=root/'cells.json'
    if not p.exists():
        with p.open("xb") as f:f.write(raw)
    need(p.read_bytes()==raw,'reader dataset')
