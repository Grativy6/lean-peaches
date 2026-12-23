"""Independent small-table check and construction of one compatible record per branch."""
from pathlib import Path
from math import comb, gcd, lcm, prod
import json
here=Path(__file__).resolve().parent
def need(p,why):
    if not p:raise ValueError(why)
def save(file,d):
    data=(json.dumps(d,separators=(',',':'))+'\n').encode()
    path=here/file
    if not path.exists():
        with path.open('xb') as f:f.write(data)
    need(path.read_bytes()==data,file)
def count(n):
    return sum(comb(n,j) for j in range(17))
def primes_to(q):
    flags=[True]*(q+1)
    for v in range(2,q+1):
        if flags[v]:
            for x in range(v*v,q+1,v):flags[x]=False
    return [i for i in range(17,q+1) if flags[i]]
def rows(q):
    ans=[1]*17
    values={}
    for x in range(q):
        values.setdefault(ans[16],[]).append(x)
        for j in range(16,0,-1):ans[j]=(ans[j]+ans[j-1])%q
    return values
def cycle(q):
    for i in range(1,q):
        if pow(2,i,q)==1:return i
    raise ValueError(q)
def join(picks):
    x=0;m=1
    for q,s in picks:
        x+=((s-x)*pow(m,-1,q)%q)*m
        m*=q
        need(x%q==s,'CRT')
    return x
def main():
    data=json.loads((here/'tables.json').read_bytes())
    P=lcm(*range(1,71));M=lcm(*range(1,72))
    z=16+18*P;twin=16+17*P
    need([P,M,z]==[int(data[t]) for t in ['P','M','alias']] and M==P*71,'period')
    ps=primes_to(11503)
    family=[q for q in ps if (q-1)%71==0]
    need(len(ps)==1382 and ps[-1]==11503 and len(family)==19,'prime list')
    tables={t['q']:t for t in data['tables']}
    need(sorted(tables)==sorted(family+[163,1621]),'table coverage')
    values={}
    for q,v in tables.items():
        values[q]=rows(q)
        need(cycle(q)==v['d'] and int(v['image'],16)==sum(1<<d for d in values[q]),q)
    need(len(values[11503])==7242,'rows at last prime')
    print('PASS',sum(tables),'row residues via Pascal,',len(tables),'cycles and complete images')
    alt=[a+P*i for i in range(1,71) for a in [*range(17),32]]
    path=[]
    for q in family[:-1]:
        need(M%tables[q]['d']==0,q)
        alt=[b for b in alt if pow(2,b,q) in values[q]]
        path.append([q,len(alt)])
    need(alt==[z],'old labels')
    need(all(x in values[q][pow(2,z,q)] and d==tables[q]['d'] for q,x,d in data['rows']),'exhibits')
    print('PASS one survivor among 1260 new positions, after 18 relevant tables')
    gates=[163,1621,11503]
    def card(q,v):
        d=tables[q]['d'];j=d//gcd(M,d)
        tests=[pow(2,v+M*i,q) for i in range(j)]
        need(j==len(set(tests))==3,q)
        return dict(cycle=d,values=tests,available=[values[q].get(x,[]) for x in tests])
    panels={q:card(q,z) for q in gates}
    other={q:card(q,twin) for q in gates[1:]}
    need([panels[q]['values'] for q in gates]==[[10,62,91],[696,920,5],[10441,2387,10178]],'turns')
    need([[i for i,x in enumerate(panels[q]['available']) if x] for q in gates]==[[0,2],[0],[]],'phases')
    need([[i for i,x in enumerate(other[q]['available']) if x] for q in gates[1:]]==[[2],[0,1]],'pair')
    common=11505874; s=count(common)
    need(s%1621==696 and s%11503==7395 and common%1621==16 and common%11503==2874,'same row')
    print('PASS all three choices, two incompatible prime readings on the same row',common)
    records=[]
    for i,cap in enumerate([11502,162,1620]):
        prefix=[q for q in ps if q<=cap]
        new=[q for q in prefix if (q-1)%71==0 or (q-1)%81==0]
        # Impose the selected turn at the relevant primes and use the old row 16 elsewhere.
        w=lcm(P,*(q-1 for q in prefix if q not in new))
        d=lcm(3*M,*(q-1 for q in new))
        r=z+M*i;g=gcd(w,d)
        need((16-r)%g==0,'common phase')
        b=r+d*(((16-r)//g*pow(d//g,-1,w//g))%(w//g))
        need(b%(3*M)==r and b%M==z,'one exponent')
        picks=[(q,values[q][pow(2,b,q)][0] if q in values and q in new else
                next(x for x in range(q) if count(x)%q==pow(2,b,q)) if q in new else 16)
               for q in prefix]
        n=join(picks+[(65536,0)])
        c=count(n)
        need(c>1 and c%2==1 and n>33 and c.bit_count()>1,i)
        need(all(c%q==pow(2,b,q) for q in prefix),i)
        need(c%(cap+1)!=pow(2,b,cap+1) and pow(2,b,cap+1) not in values[cap+1],i)
        records.append(dict(turn=i,cap=cap,through=len(prefix),n=hex(n),b=hex(b),rowBits=n.bit_length(),
            exponentBits=b.bit_length(),countBits=c.bit_length(),last=c%(cap+1)))
        print('PASS turn',i,'matched',len(prefix),'tests through',cap,'and failed at',cap+1)
    save('witnesses.json',records)
    save('cells.json',dict(P=str(P),M=str(M),z=str(z),twin=str(twin),panels=panels,other=other,
        primes=ps,path=path,records=records,common=common))
    print('PASS arithmetic and reader inputs')
if __name__=='__main__':main()
