"""Test the streaming Rust reader by cumulative cuts and enumeration of hidden tables."""
from collections import Counter, defaultdict
from itertools import accumulate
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

def cells(a,b):
    require(1<=len(a)<=65 and len(b)==len(a)+1,"Need one more new bin and at most 65 old bins")
    if sum(a)!=sum(b):
        return dict(kind='total',left=sum(a),right=sum(b))
    lo,hi=tuple(accumulate(a,initial=0)),tuple(accumulate(b))
    for i,j in enumerate(hi[:-1]):
        if j<lo[i]:return dict(kind="below",i=i,gap=lo[i]-j)
        if j>lo[i+1]:return dict(kind="above",i=i,gap=j-lo[i+1])
    s=tuple(j-i for i,j in zip(lo,hi[:-1]))
    y=tuple(i-j for i,j in zip(lo[1:],hi))
    # Count every choice of the departing witness with each machine.
    N=len(a)
    drop=tuple((N-i)*b[i]+(i+1)*b[i+1] for i in range(N))
    same=all(N*y[i]==(i+1)*b[i+1] for i in range(N))
    require(same==(drop==tuple(N*x for x in a)),'Named deletion comparison')
    result=dict(kind='fits',silent=s,voice=y,drop=drop,same=same)
    if N==3:
        lower=y[0]+s[2]
        result["span"]=(lower,lower+a[1])
    return result

def csv(xs):return ",".join(map(str,xs))

def query(a,b):return f'audit {csv(a)} {csv(b)}'

def display(r):
    tag=r['kind']
    if tag=='total':return f"total {r['left']} {r['right']}"
    if tag!='fits':return f"{tag} {r['i']} {r['gap']}"
    return ' '.join([tag,csv(r['silent']),csv(r['voice']),csv(r['drop']),
                     'same' if r['same'] else 'different',csv(r['span']) if 'span' in r else '-'])

def build(d,opt):
    output=d/f'panel{opt}'
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                    str(ROOT/'panel.rs'),'-o',str(output)],timeout=90,check=True)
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

def collapse(s,y):
    return tuple(a+b for a,b in zip(s,y)),tuple(a+b for a,b in zip(s+(0,),(0,)+y))

def sites(c):
    a=[0]*3
    b=[0]*4
    faults=0
    for i,v in enumerate(c):
        peach,pear,bell=i//4,i//2%2,i%2
        a[peach+pear]+=v
        b[peach+pear+bell]+=v
        if peach!=bell:faults+=v
    return (tuple(a),tuple(b)),faults

def realize(s,y,k):
    low=y[0]+s[2]
    x=min(s[1],k-low)
    z=k-low-x
    return (s[0],y[0],s[1]-x,z,x,y[1]-z,s[2],y[2])

def enumerate_voices():
    pairs=defaultdict(set)
    n=0
    for mass in range(9):
        for c in parts(mass,8):
            key,f=sites(c)
            pairs[key].add(f)
            n+=1
    for (a,b),vals in pairs.items():
        r=cells(a,b)
        l,u=r['span']
        require(vals==set(range(l,u+1)),(a,b,vals))
        require((0 in vals)==(a==(b[0],b[1]+b[2],b[3])),(a,b))
        for k in vals:
            c=realize(r['silent'],r['voice'],k)
            require(min(c)>=0 and sites(c)==((a,b),k),'Incorrect realization')
    print('PASS eight-pattern populations',n,'distinct pairs',len(pairs))

def test(progs):
    counts=Counter()
    batch=[]
    for size in range(1,6):
        for mass in range(7):
            unique={}
            for panel in parts(mass,2*size):
                s,y=panel[:size],panel[size:]
                ab=collapse(s,y)
                require(ab not in unique,'Duplicate reconstruction')
                unique[ab]=(s,y)
            counts['panel']+=len(unique)
            for a in parts(mass,size):
                for b in parts(mass,size+1):
                    r=cells(a,b)
                    counts[r['kind']]+=1
                    require((r['kind']=='fits')==((a,b) in unique),(a,b))
                    if r['kind']=='fits':
                        require(unique[a,b]==(r['silent'],r['voice']),'Wrong split')
                    batch.append((query(a,b),display(r)))
                    if len(batch)==4096:
                        compare(progs,batch)
                        batch=[]
    compare(progs,batch)
    print('PASS all equal-total row pairs',dict(counts))
    large=(1_000_000,)*65
    cases=[((1,),(0,0)),((0,),(0,1)),((76,72,44),(55,63,45,29)),
           ((76,72,44),(76,36,36,44)),(large,(0,)+large),(large,large+(0,)),
           (large,large+(1,)),((0,)*65,(0,)*66)]
    bad=['','audit','unsafe 0 0,0','audit 0','audit 0 0','audit 0,1 0,1',
         'audit -1 0,0','audit ١ 1,0','audit 01 1,0','audit 1 0,1 extra',
         'audit 0 0,','audit 0 0,,0','audit 0 1, 0','audit 1 1.0,0',
         'audit 0\t0,0','audit 1000001 0,0','audit 0 0,1000001','x'*2049,
         query((0,)*66,(0,)*67)]
    compare(progs,[(query(a,b),display(cells(a,b))) for a,b in cases]+[(s,'invalid') for s in bad])
    print('PASS',len(cases),'selected inputs,',len(bad),'invalid requests per build')
    # Two extra voices can move two bins. These two ledgers have the same visible rows.
    def totals(pairs):
        return Counter(i for i,j in pairs),Counter(j for i,j in pairs)
    first=[(0,1),(1,2)]
    second=[(0,2),(1,1)]
    require(first!=second and totals(first)==totals(second) and
            all(0<=j-i<=2 for i,j in first+second),'two-witness control')
    print('PASS two added witnesses can lose uniqueness',first,second)

if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(ROOT/'panel.rs'))
    with TemporaryDirectory() as td:
        test([build(Path(td),opt) for opt in (0,3)])
    enumerate_voices()
