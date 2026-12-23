"""Standalone exact checks and examples for The seventeenth test. Python 3.11+."""
from pathlib import Path
import json
from math import comb,lcm,prod
root=Path(__file__).resolve().parent
def need(ok,note):
    if not ok:raise ValueError(note)
def emit(name,o):
    row=(json.dumps(o,separators=(',',':'))+'\n').encode()
    p=root/name
    if not p.exists():
        with p.open('xb') as file:file.write(row)
    need(p.read_bytes()==row,p)
    print('PASS',name,len(row),'bytes')
def ways(n):
    return sum(comb(n,j) for j in range(17))
def sieve():
    arr=[True]*17978
    for i in range(2,135):
        for j in range(i*i,len(arr),i):arr[j]=False
    return [i for i in range(17,len(arr)) if arr[i]]
primes=sieve()
def readings(q):
    a=[1]*17;out=[]
    for x in range(q):
        out.append(a[16])
        for j in range(16,0,-1):a[j]=(a[j]+a[j-1])%q
    return out

def crt(ask):
    n,m=0,1
    for q,x in ask:
        n+=((x-n)*pow(m,-1,q)%q)*m
        m*=q
        need(n%q==x,'join')
    return n,m

def show4200():
    power=1<<4200
    watch=[];legal=[]
    for q in primes:
        sup=readings(q)
        x=power%q
        rows=[u for u,v in enumerate(sup) if v==x]
        watch.append([q,x,rows])
        if not rows:break
        legal.append((q,rows[0]))
    n,P=crt(legal)
    need(len(watch)==17 and watch[-1]==[83,30,[]] and P==107147677900122307955347471,'screen')
    need(4+(P*33-1).bit_length()==96 and 4200//16-96==166,'budget')
    lo=0;hi=1<<268
    while hi>lo+1:
        mid=(lo+hi)//2
        if ways(mid)>power:hi=mid
        else:lo=mid
    need(ways(hi)>power>=ways(lo),'bracket')
    z=16;cases=[]
    for d in range(167):
        if d and ways(z)%(1<<d):z+=1<<(d+3)
        need(ways(z)%(1<<d)==0,'low bits')
        # A whole residue class of rows has the right prime readings and low zeros.
        x,M=crt(legal+[(1<<(d+4),z%(1<<(d+4)))])
        u=hi+(x-hi)%M
        v=ways(u)
        before=4200-(v-power).bit_length()
        after=(v&-v).bit_length()-1
        need(u>16 and power<v<2*power and before>=166-d and after>=d,d)
        need(v>>(4200-(166-d))==1<<(166-d) and v%(1<<d)==0,d)
        need(all(v%q==power%q for q,_ in legal) and v%83!=30,d)
        cases.append([str(u),before,after,v%83])
    chosen=cases[83]
    need(chosen==['71270956347639663183344833735945298490015588005028887247722737190794347750096912',90,84,49],'canonical')
    ok=[d for d in range(167) if chosen[1]>=166-d and chosen[2]>=d]
    need(ok==list(range(76,85)),'one witness')
    print('PASS 4200, 167 flexible splits and nine fixed splits, 16 successes before 83')
    return watch,cases

def prime_stage(g):
    f=g['f'];P=lcm(*range(1,f));N=P*f
    z=int(g['extra']);r=g['r'];i=g['i'];cap=g['last']
    need(P==int(g['lo']) and N==int(g['hi']) and 0<i<f and 0<=r<17 and z==r+P*i,f)
    cut=[q for q in primes if q<cap]
    active=[q for q in cut+[cap] if (q-1)%f==0]
    need(cap in primes and active==[a['q'] for a in g['checks']],'active family')
    A=[*range(17),32]
    answers={u+P*j for u in A for j in range(f)}
    rows={q:x for q,x,d in g['rows']}
    need(sorted(rows)==active[:-1],'witness set')
    path=[]
    for t in g['checks']:
        q=t['q'];d=t['d']
        vals=readings(q)
        need(N%d==0 and pow(2,d,q)==1 and pow(2,P,q)!=1,'period')
        need(int(t['image'],16)==sum(1<<v for v in set(vals)),'image')
        keep=set(vals)
        now=pow(2,z,q)
        if q<cap:
            need(vals[rows[q]]==now and vals.index(now)==rows[q],'witness')
        else:
            need(now not in keep and now==g['residue'] and answers==set(A+[z]),'excluded')
        answers={v for v in answers if pow(2,v,q) in keep}
        path.append([q,len(answers)-18,now,rows.get(q)])
    need(answers==set(A),'completion')
    # A single exponent, even at primes outside the selected period.
    L=lcm(*(q-1 for q in cut if q not in rows))
    time=L*(pow(L,-1,f)*i%f)
    b=r+P*time
    need(b%N==z,'same label')
    n,T=crt([(q,rows.get(q,r)) for q in cut])
    S=ways(n)
    need(n>33 and S.bit_count()>1 and S.bit_length()<b,'false pass')
    need(all(S%q==pow(2,b,q) for q in cut) and S%cap!=pow(2,b,cap),'all tests')
    print(f'PASS {f} below {cap}: {len(cut)} shared tests, {len(active)-1} relevant primes, one extra residue, then none')
    record=dict(f=f,previous=str(P),period=str(N),cap=cap,r=r,i=i,extra=str(z),path=path,
                prefix=len(cut),rowBits=n.bit_length(),exponentBits=b.bit_length(),countBits=S.bit_length())
    return record,dict(f=f,n=hex(n),b=hex(b),Q=cap-1,extra=str(z))
def main():
    values=[];records=[]
    watch,cases=show4200()
    stages=json.loads((root/'families.json').read_bytes())
    for g in stages:
        item,raw=prime_stage(g);values.append(item);records.append(raw)
    a,b,c,d=values
    joint=int(a['extra'])+14*int(a['period'])
    need(joint==int(records[0]['b'],16)%int(b['period']),'shared record')
    need([i for i in range(101) if all(pow(2,int(a['extra'])+i*int(a['period']),q)
        in set(readings(q)) for q,_,_,_ in b['path'])]==[14],'unique overlapping label')
    need(joint!=int(b['extra']) and joint%(int(b['period'])//97)==12,'different questions')
    B=int(d['period'])//16+3
    need(B==4850450862254548893366439870992735415465548303 and
         (B+7)//8==606306357781818611670804983874091926933193538,'bound')
    need(int(d['period'])//int(a['period'])==1113121,'factor')
    print('PASS multiplier 101. Copy 79 under a premise and copy 14 without it.')
    emit('witnesses.json',records)
    emit('cells.json',dict(watch=watch,cases=cases,stages=values,shared=str(joint),floor=str(B)))
if __name__=='__main__':main()
