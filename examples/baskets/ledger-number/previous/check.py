"""Independent cumulative and path calculations for two reviewers."""
from collections import Counter, defaultdict
from itertools import accumulate,product
from pathlib import Path
from tempfile import TemporaryDirectory
import re, subprocess
from verify import ROOT, digest, require

def numbers(s):
    require(re.fullmatch(r"(?:0|[1-9][0-9]{0,6})(?:,(?:0|[1-9][0-9]{0,6}))*",s),
            "Use comma-separated whole numbers with no padding")
    xs=tuple(map(int,s.split(",")))
    require(max(xs)<=1_000_000, "Bin exceeds one million units")
    return xs

def cover(r):
    # Last vertex paid or unpaid. Reconstruct a cheapest cover preferring to skip on ties.
    n=len(r)
    cost=[0]*(n+1)
    paid=[False]*(n+1)
    for i in range(2,n+1):
        alternatives=cost[i-2]+r[i-2],cost[i-1]+r[i-1]
        cost[i]=min(alternatives)
        paid[i]=alternatives[1]<alternatives[0]
    result=[0]*n
    end=n
    while end>=2:
        end-=1 if paid[end] else 2
        result[end]=r[end]
    require(sum(result)==cost[n] and all(result[i]==r[i] or result[i+1]==r[i+1]
             for i in range(n-1)),'bad cover')
    return tuple(result)

def summarize(a,b):
    n=len(a)
    require(1<=n<=65 and len(b)==n+2,'Need two more new bins and at most 65 old bins')
    if sum(a)!=sum(b):return dict(kind='total',left=sum(a),right=sum(b))
    A=tuple(accumulate(a+(0,0),initial=0))
    B=tuple(accumulate(b,initial=0))
    for i in range(n+2):
        bottom,top=A[max(0,i-1)],A[i+1]
        if B[i+1]<bottom:return dict(kind="below",i=i,gap=bottom-B[i+1])
        if B[i+1]>top:return dict(kind="above",i=i,gap=B[i+1]-top)
    forced=[max(0,A[i]-B[i+1]) for i in range(n+1)]
    singles=tuple(A[i+1]-B[i+1]-forced[i]-forced[i+1] for i in range(n))
    floor=tuple(forced[1:])
    price=cover(singles)
    edge=[]
    for i in range(n):
        x=singles[i]-(edge[-1] if edge else 0)
        edge.append(min(x,singles[i+1] if i+1<n else 0))
    require(min(singles)>=0 and min(edge)>=0 and sum(edge)==sum(price),'witness and ceiling differ')
    maxima=tuple(floor[i]+min(singles[i],(singles+(0,))[i+1]) for i in range(n))
    return dict(kind='fits',low=sum(floor),high=sum(floor)+sum(price),base=floor,
                room=singles,peak=tuple(edge),price=price,windows=maxima)

def ledger(s,t,d):
    n=len(s)
    require(len(t)==len(d)==n and min(s+t+d)>=0,'invalid ledger')
    a=tuple(x+y+z for x,y,z in zip(s,t,d))
    b=tuple(x+y+z for x,y,z in zip(s+(0,0),(0,)+t+(0,),(0,0)+d))
    return a,b

def select(a,b,r,k):
    if r['kind']!='fits':return r
    if k<r['low']:return dict(**r,status='low')
    if k>r['high']:return dict(**r,status='high')
    target=k-r['low']
    spent=tuple(min(target,v) for v in accumulate(r['peak'],initial=0))
    z=tuple(b-a for a,b in zip(spent,spent[1:]))
    d=tuple(x+y for x,y in zip(r['base'],z))
    t=tuple(r['room'][i]-z[i]-((0,)+z)[i] for i in range(len(a)))
    s=tuple(v-y-x for v,x,y in zip(a,d,t))
    require(sum(d)==k and ledger(s,t,d)==(a,b),'wrong plan')
    return dict(**r,status='yes',stays=s,singles=t,doubles=d)

def csv(xs):return ",".join(map(str,xs))
def query(a,b,k):return f'audit {k} {csv(a)} {csv(b)}'

def display(r):
    tag=r['kind']
    if tag=='total':return f"total {r['left']} {r['right']}"
    if tag!='fits':return f"{tag} {r['i']} {r['gap']}"
    words=['fits',str(r['low']),str(r['high'])]+[csv(r[key]) for key in ['base','room','peak','price','windows']]
    words.append(r['status'])
    if r['status']=='yes':words.extend(csv(r[key]) for key in ['stays','singles','doubles'])
    return ' '.join(words)

def build(d,opt):
    output=d/f'panel{opt}'
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                    str(ROOT/'twomore.rs'),'-o',str(output)],timeout=90,check=True)
    return output

def compare(programs,batch):
    if not batch:return
    text='\n'.join(k for k,v in batch)+'\n'
    for prog in programs:
        p=subprocess.run([prog],input=text,capture_output=True,text=True,timeout=45,check=True)
        answers=p.stdout.splitlines()
        require(len(answers)==len(batch) and not p.stderr,'One answer per line')
        for (cmd,y),v in zip(batch,answers):
            require(y==v,(prog.name,cmd,y,v))

def parts(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in parts(n-i,k-1):yield (i,)+tail

def test(progs):
    counts=Counter()
    batch=[]
    for n in range(1,6):
        for mass in range(6):
            ways=defaultdict(list)
            for c in parts(mass,n*3):
                ways[ledger(c[0::3],c[1::3],c[2::3])].append(c)
                counts['ledgers']+=1
            for a in parts(mass,n):
                for b in parts(mass,n+2):
                    r=summarize(a,b)
                    cases=ways.get((a,b))
                    counts[r['kind']]+=1
                    require(bool(cases)==(r['kind']=='fits'),(a,b))
                    if cases:
                        doubles=[x[2::3] for x in cases]
                        values={sum(x) for x in doubles}
                        require(values==set(range(r['low'],r['high']+1)),'gap or wrong endpoint')
                        require(len(cases)==len(set(doubles)) and (len(cases)==1)==(len(values)==1),'uniqueness')
                        require(tuple(map(min,zip(*doubles)))==r['base'],'forced doubles')
                        require(tuple(map(max,zip(*doubles)))==r['windows'],'per-bin ceilings')
                        counts['unique']+=(len(cases)==1)
                        counts['overcount']+=(sum(r['windows'])>r['high'])
                        for d in doubles:
                            z=[i-j for i,j in zip(d,r['base'])]
                            require(all(i+j<=h for i,j,h in zip([0]+z,z,r['room'])),'trade')
                        brute=min(sum(w*q for w,q in zip(mask,r['room']))
                            for mask in product([0,1],repeat=n)
                            if all(x+y for x,y in zip(mask,mask[1:])))
                        require(brute==sum(r['price']),'cover')
                    for k in range(mass+2 if cases else 1):
                        out=select(a,b,r,k)
                        if cases:
                            require((k in values)==(out['status']=='yes'),'target')
                            if k in values:
                                plan=tuple(x for v in zip(out['stays'],out['singles'],out['doubles']) for x in v)
                                require(plan in cases,'made up ledger')
                        counts['queries']+=1
                        batch.append((query(a,b,k),display(out)))
                        if len(batch)==4096:
                            compare(progs,batch)
                            batch=[]
    compare(progs,batch)
    print('PASS all equal-mass pairs, old bins 1–5, mass 0–5',dict(counts))

def edges(progs):
    large=(1_000_000,)*65
    cases=[((2,1,2),(0,2,1,2,0),2),((7,2,6,2,6),(1,4,6,3,4,4,1),6),
           ((0,),(0,1,0),0),((1,),(0,0,0),1),(large,(0,0)+large,65_000_000),
           (large,(0,)+large+(0,),24_000_001),(large,large+(0,0),0),
           (large,large+(0,1),0),((0,)*65,(0,)*67,0),
           ((1_000_000,),(0,799_999,200_001),200_001)]
    bad=['','audit','audit 0 0 0,0','audit 0 0','audit 0 0 0,0,0,0',
         'audit 0 -1 0,0,0','audit 0 ١ 1,0,0','audit 0 01 1,0,0','audit 1 1 1,0,0 extra',
         'audit 0 0 0,0,','audit 0 0 0,,0','audit 0 0 1, 0,0','audit 1 1 1.0,0,0',
         'audit 0 0\t0,0,0','audit 0 1000001 0,0,0','audit 0 0 0,0,1000001','x'*2049,
         query((0,)*66,(0,)*68,0),'audit -1 0 0,0,0','audit 00 0 0,0,0','audit 65000001 0 0,0,0']
    batch=[(query(a,b,k),display(select(a,b,summarize(a,b),k))) for a,b,k in cases]
    compare(progs,batch+[(s,'invalid') for s in bad])
    print('PASS',len(cases),'selected inputs,',len(bad),'invalid requests per build')

if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(ROOT/'twomore.rs'))
    with TemporaryDirectory() as td:
        tools=[build(Path(td),opt) for opt in (0,3)]
        edges(tools)
        test(tools)
