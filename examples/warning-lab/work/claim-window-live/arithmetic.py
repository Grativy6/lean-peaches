"""Exact finite controls. No proof output or browser data file is read."""
from collections import Counter
from functools import lru_cache
from math import comb

def need(cond,*msg):
    if not cond:raise ValueError(msg)

def S(n,k):
    return sum(comb(n,j) for j in range(k+1))

# Label i represents row 15+i. Compute the period directly.
samples=[S(15+i,14)%2 for i in range(511)]
need(samples[:16]==[1,1]+[0]*14,'pattern')
need(samples[16:]==samples[:-16],'period check')
def pattern(i):
    return sum(samples[i+t]<<t for t in range(16))
rows=[pattern(i) for i in range(15)]
cols=[sum(samples[i+t]<<i for i in range(15)) for t in range(16)]
need(all(c.bit_count()<=2 for c in cols),'column weight')

def fixed():
    bins=Counter()
    for mask in range(65536):
        if len({r&mask for r in rows})==15:bins[mask.bit_count()]+=1
    need(min(bins)==10,'fixed read count')
    m=sum(1<<t for t in range(14) if t%3!=2)
    need(len({r&m for r in rows})==15,'two of three')
    for w in range(16):
        need((len({r%2**w for r in rows})==15)==(w>=14),'prefix',w)
    print("PASS all 65536 fixed subsets. Counts of usable masks by size",dict(sorted(bins.items())))

# Independent minimax recurrence. At each nontrivial node examine all
# queries that split its possible phases. Repeats give no information.
@lru_cache(None)
def depth(S):
    if not S&(S-1):return 0
    return 1+min(max(depth(S&c),depth(S&~c)) for c in cols if (S&c) and (S&~c))

def adaptive():
    allrows=(1<<15)-1
    need(depth(allrows)==8,'late bit')
    floor=16
    for left in range(1<<15):
        right=left^allrows
        # A late copy of each live row needs the opposite bit from that
        # row. For each tree keep one such additional silent phase.
        # All retained rows for that tree now need distinct responses.
        a=depth(left|(right&-right))
        b=depth(right|(left&-left))
        floor=min(floor,max(a,b))
    need(floor==5,'early lower')
    print('PASS adaptive depth 8. All 32768 early live-note assignments force depth at least',floor)

def route(n,mode):
    active=n<=29
    phase=(n-15)%16
    early=(phase>=8)^ (not active)
    if mode=='ten':taps=[t for t in range(14) if t%3!=2]
    elif mode=='fourteen':taps=list(range(14))
    else:
        scan=([2,4,6,8] if early else [0,10,12,14]) if mode=='five' else [0,3,5,7,9,11,13]
        taps=[]
        for t in scan:
            taps.append(t)
            if samples[phase+t]:
                taps.extend([t+1]*(len(scan)+1-len(taps)))
                break
        else:taps.append(15)
    return (int(early if mode=='five' else active),tuple((t,samples[phase+t]) for t in taps))

def programs():
    for name,cap in [('fourteen',14),('ten',10),('eight',8),('flag',8),('five',5)]:
        by_report={}
        for n in range(15,15+16*64):
            r=route(n,name)
            expected=29-n if n<=29 else None
            need(len(r[1])==cap and by_report.setdefault(r,expected)==expected,n,name)
        print('PASS',name,'1024 starts',len(by_report),'observed messages')

def short():
    for k in range(1,129):
        m=2**k.bit_length()
        reads=[S(n,k)%2 for n in range(k+1,3*k+1)]
        i=(k if 2*k==m else m)-k
        need(reads[i:i+k-1]==reads[i+1:i+k],'short collision',k)
        need(len({tuple(reads[j:j+k]) for j in range(k+1)})==k+1,'phase',k)
    print('PASS exact prefix lengths at 1 through 128 for the live starts')

if __name__=='__main__':
    fixed()
    adaptive()
    programs()
    short()
