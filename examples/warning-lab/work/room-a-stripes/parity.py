"""Symbolic binary classes for the local parity test. See PARITY.md.
Search arithmetic uses geometric series modulo powers of two. The optional
second pass in parity_check.py checks complete integer products instead.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import sys

HOME = Path(__file__).resolve().parent
ARCHIVE = HOME.parents[1]/"receipt-archives/2026-12-22-room-a-stripes/parity-verified"
LIMIT = 384
SEED, WIDTH, END = 10, 72, 80


def need(ok,what):
    if not ok:
        raise ArithmeticError(what)


def val(n):
    return (n & -n).bit_length()-1 if n else LIMIT+1


@lru_cache(512)
def weights(k):
    return [1]


def weight(k,i):
    if i>k:
        return 0
    w = weights(k)
    while len(w)<=i:
        j=len(w)
        w.append(-2*w[-1]*(k+1-j)//j)
    return w[i]


@lru_cache(128)
def setup(a,d):
    # Terms with i >= LIMIT cannot affect any result below this precision.
    shifts = [d-min(d,val(a-i)) for i in range(LIMIT)]
    u = min(i+shifts[i]-(i.bit_length()-1) for i in range(1,LIMIT))
    v = min(i+shifts[i]-2*(i.bit_length()-1) for i in range(2,LIMIT))
    return shifts,u,v


@lru_cache(32768)
def inverse(j):
    need(j%2==1,"odd denominator required")
    return pow(j,-1,1<<LIMIT)


def first_layer(a,k,shifts,cap):
    # Signs alternating with the power do not affect order or parity.
    # Keep the low bits only. None signifies that no unit was visible.
    terms = {}
    mask = (1<<cap)-1
    if a<cap and a<=k:
        h = val(weight(k,a))
        if h<cap:
            terms[0]=1<<h
    for j in range(min(k+1,cap)):
        step = shifts[j]
        if not step or j+step>=cap:
            continue
        z = weight(k,j)
        cost = val(z)
        if cost+step>=cap:
            continue
        factor = (inverse((a-j)>>val(a-j))<<step)&mask
        z &= mask
        for ell in range(1,(cap-1-cost)//step+1):
            z = (z*factor)&mask
            terms[ell]=(terms.get(ell,0)+z)&mask
    low = min((val(x) for x in terms.values()),default=cap)
    if low>=cap:
        return None
    return low,tuple(sorted(i for i,x in terms.items() if x>>low&1))


def determine(a,d,b,e):
    shifts,u,v = setup(a,d)
    # Try one sample first. A two-sample certificate can exploit
    # cancellation of the first difference across the whole residue class.
    first = min(LIMIT,e+u)
    z = first_layer(a,b,shifts,first)
    if z is None:
        second = min(LIMIT,2*e+v)
        if second<=first:
            return None
        z = first_layer(a,b,shifts,second)
        if z is None or first_layer(a,b+(1<<e),shifts,z[0]+1)!=z:
            return None
    return z[0],z[1][-1]


def partition(a,d,b=0,e=0):
    need(e<=176,("unresolved class",a,d,b,e))
    z = determine(a,d,b,e)
    if z is None:
        yield from partition(a,d,b,e+1)
        yield from partition(a,d,b+(1<<e),e+1)
    else:
        yield b,e,*z


def search():
    stats=Counter()
    log=[]
    trace=sha256()
    def split(a,d,b=0,e=0):
        stats['partitions']+=1
        rows=list(partition(a,d,b,e))
        trace.update(f"{a},{d},{b},{e}={rows}\n".encode())
        for k,f,m,L in rows:
            stats['classes']+=1
            stats['bits']=max(stats['bits'],f)
            stats['order']=max(stats['order'],m)
            need(0<=L<=3,("higher symbol",a,d,k,f,m,L))
        return rows
    active=[]
    checkpoint=None
    for d in range(1,END+1):
        nxt=[]
        if d<=SEED:
            for a in range(1<<d):
                for k,e,m,L in split(a,d):
                    # Check every shallow triple including the last seed level.
                    if L==3:
                        for j in (a,a+(1<<d)):
                            for row in split(j,d+1,k,e):
                                need(row[-1]>0,("zero child",a,d,k,e,row))
                    if L==3 or L==2 and a<=WIDTH*a.bit_count():
                        nxt.append((a,k,e,m,L))
        else:
            for a,b,f,_,old in active:
                # After WIDTH a new leading one puts the address outside
                # the region needed for either bound in the theorem.
                if d>WIDTH and old==2:
                    continue
                for k,e,m,L in split(a,d,b,f):
                    if old==3:
                        need(L>0,("left zero",a,d,k,e))
                    if L==3 or (d<=WIDTH and L==2 and a<=WIDTH*a.bit_count()):
                        nxt.append((a,k,e,m,L))
                    if old==2 and L==0 and d<=WIDTH:
                        y = a+(1<<(d-1))
                        for v,w,z,t in split(y,d,k,e):
                            if t==3:
                                nxt.append((y,v,w,z,t))
                if old==3 and d<=WIDTH:
                    y = a+(1<<(d-1))
                    for k,e,m,L in split(y,d,b,f):
                        need(L>0,("right zero",y,d,k,e))
                        if L==3:
                            nxt.append((y,k,e,m,L))
        active=sorted(nxt)
        triples=[r for r in active if r[-1]==3]
        if d==WIDTH:
            checkpoint=[list(t) for t in triples]
        log.append([d,len(active),len({row[0] for row in triples}),len(triples)])
        if d%10==0 or d>=WIDTH:
            print("depth, retained classes, triple addresses, triple classes",*log[-1],flush=True)
    need(not active and checkpoint is not None,"unresolved final frontier")
    return dict(scope=dict(seed=SEED,width=WIDTH,stop=END,precision_limit=LIMIT),
                stats=dict(stats),trace=trace.hexdigest(),levels=log,frontier=checkpoint,
                source=sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=="__main__":
    result=search()
    file=ARCHIVE/'parity-classes.json'
    if sys.argv[1:]==['--record']:
        with file.open('x') as out:
            out.write(json.dumps(result,separators=(',',':'))+'\n')
    else:
        need(sys.argv[1:]==[] and result==json.loads(file.read_bytes()),"record differs")
    print(result['stats'])
