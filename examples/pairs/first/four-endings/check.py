"""Rebuild all visited words using exact integer products, without the counting rule."""
from functools import lru_cache
from math import prod
from pathlib import Path
import carry

S = 41
CAP = 137
A = 138
VIABLE = {(2,0):'left',(0,2):'right',(1,1):'separate',(0,0):'lost'}


def v(x):
    return (x & -x).bit_length()-1 if x else 10**8


@lru_cache(maxsize=128)
def basis(a):
    # Divide the same product by each individual linear factor,
    # independently of the forward interpolation recurrence.
    assert a>=138 and a%256==A
    first = [1,0,0,0]
    for j in range(CAP+1):
        first = [(a-j)*x+y for x,y in zip(first,[0]+first)]
    assert first[0] == prod(a-i for i in range(CAP+1))
    terms = []
    for j in range(CAP+1):
        last = 0
        col = []
        for x in first:
            last,rem = divmod(x-last,a-j)
            assert rem==0
            col.append(last)
        terms.append(tuple(col))
    return terms


def reading(k,y,s):
    a = A+256*y
    d = 8+s
    assert a < 2**d
    w = 1
    col = [0]*4
    for i,coeff in enumerate(basis(a)):
        for j,c in enumerate(coeff):
            col[j] += c*w
        w,rem = divmod((-2)*(k-i)*w,i+1)
        assert rem==0
    orders = [v(x)+d*i for i,x in enumerate(col)]
    low = min(orders)
    assert low < 131+4*(3+s)  # certified lower bound for all columns beyond these
    assert low+d <= 135+CAP
    return max(j for j,z in enumerate(orders) if z==low)


def verdict(k,y,s):
    return VIABLE[reading(k,y,s+1),reading(k,y+2**s,s+1)]


def direct(k,t):
    y=0
    for s in range(t):
        a=verdict(k,y,s)
        if a in ['lost','separate']:
            return a
        if a=='right':
            y+=2**s
    return 'pending'


def track(b):
    live={b:0}
    stages=[dict(live=live,lost=0,separate=0,bill=0)]
    for s in range(S):
        older=stages[-1]
        lost,separate=4*older['lost'],4*older['separate']
        new={}
        for k,y in live.items():
            for digit in range(4):
                n=k+(digit<<(7+2*s))
                action=verdict(n,y,s)
                if action=='lost':
                    lost+=1
                elif action=='separate':
                    separate+=1
                else:
                    assert n not in new
                    new[n]=y+((action=='right')<<s)
        bill=older['bill']+4*len(live)
        live=new
        stages.append(dict(live=live,lost=lost,separate=separate,bill=bill))
    return stages


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    assert (Path(__file__).resolve().parent/'lean/pinned/Carry.lean').read_text(encoding='utf8')==carry.adapt()
    print('MATCH the wider deductions against their original source selections')
    for b in [59,78]:
        stages=track(b)
        for t,o in enumerate(stages):
            size=4**t
            p=len(o['live'])
            assert o['lost']+o['separate']+p==size
            if t>=2:
                if b==59:
                    assert p==0 and 4*o['lost']==3*size and o['bill']==12
                else:
                    assert p==4 and 12*o['lost']+32==11*size and o['bill']==16*t-20
            if t in [0,1,2,3,38,39,40,41]:
                print(b,t,'lost',o['lost'],'separate',o['separate'],'pending',p,'probes',o['bill'])
            if t<=3:
                check=[direct(b+(i<<7),t) for i in range(size)]
                assert check.count('lost')==o['lost'] and check.count('separate')==o['separate']
        for n,y in sorted(stages[-1]['live'].items()):
            assert direct(n,S)==direct(n+(97<<89),S)=='pending'
            print('word',n,'at address',A+256*y,'mod 2^49')
    print('PASS 648 branch tests. Four words still carry the pair.')
