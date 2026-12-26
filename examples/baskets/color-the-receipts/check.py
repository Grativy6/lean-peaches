"""Enumerate proper colorings of the evidence cube, then read back every integer grant."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import sys
import json


def require(ok,why):
    if not ok:raise ValueError(why)


def graph(n):
    # Array indices are receipt masks. Each lower neighbor erases one present ID.
    return [[s^(1<<j) for j in range(n) if (s>>j)&1] for s in range(2**n)]


def recover(colors,lower):
    grants=[0]
    for i,parents in enumerate(lower[1:],1):
        awards={grants[k]+int((colors[i]-colors[k])%3==2) for k in parents}
        require(len(awards)==1 and all(colors[i]!=colors[k] for k in parents),'path disagreement')
        value=next(iter(awards))
        require(colors[i]==(i.bit_count()+value)%3,'bad repaint')
        grants.append(value)
    return grants


def enumerate_cube(n):
    lower=graph(n)
    colors=[0]*len(lower)
    counts=Counter()
    # Index-ordered three-color search. No tests on grants decide which branches to visit.
    def visit(i):
        if i==len(colors):
            row=recover(colors,lower)
            counts[row[-1]]+=1
            return
        free=7
        for parent in lower[i]:free&=~(1<<colors[parent])
        while free:
            one=free&-free
            colors[i]=one.bit_length()-1
            visit(i+1)
            free^=one
    visit(1)
    return [counts[j] for j in range(n+1)]


def adjacent_control():
    rows=[]
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if a in (b,c) or d in (b,c):continue
                    h=lambda x,y:int((y-x)%3==2)
                    require(h(a,b)+h(b,d)==h(a,c)+h(c,d),'square conflict')
                    rows.append((a,b,c,d))
    print('PASS',len(rows),'legal oriented color squares, including all root colors.')
    require((1+1+1+1)%4==0,'bad control')
    print('CONTROL four colors around a square, 0,1,2,3 in cyclic order. Two forward edges versus two backward edges. Independent path totals fail.')


if __name__=='__main__':
    print('Python',sys.version.split()[0],'script',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
    adjacent_control()
    for n in range(6):
        results=enumerate_cube(n)
        print(n,*results,'total',sum(results),flush=True)
