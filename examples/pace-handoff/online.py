"""Forward-only replay. All amounts are exact. One weight per pattern.

The rule sees a marked clock table and a current clock table. Only the
finite test harness supplies an upper bound on the number of iterations.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import sys


def face(weights):
    # (latest date, change count) -> total mass
    return {(0,0):weights[0],**{
        (r,f):y*comb(r-1,f-1) for r,y in enumerate(weights) if r and y
        for f in range(1,r+1)
    }}


def next_payment(old,now):
    unit=now.get((1,1),0)
    if not unit:
        return 'empty',Q(0)
    if not old:
        return 'before',unit/2
    dates={r for (r,f),v in now.items() if f==1 and v}
    if all(old.get((r,1),0) for r in dates):
        return 'wait',unit/2
    latest=max(dates)
    for (r,f),value in now.items():
        if value and 0<f<latest and Q(f,r)==Q(f+1,latest+1):
            return 'tie',unit/2
    return 'full',unit


def update(weights,m):
    assert 0<=m<=min(weights)
    return [a-m for a in weights]+[m]


def proof_of_mass(weights):
    return weights[0]+sum((1<<(r-1))*w for r,w in enumerate(weights) if r)==1


def replay(turns,x):
    assert 2<=turns and 0<x<=Q(1,2)
    table=[1-x,x]
    old=None
    rows=[]
    for j in range(1,128):
        assert proof_of_mass(table)
        now=face(table)
        if j==turns-1:
            old=now
        mode,due=next_payment(old,now)
        if old:
            rows.append([j+1,mode,str(due)])
        table=update(table,due)
        if mode=='empty':
            assert proof_of_mass(table)
            assert rows[-2][1]=='full'
            assert table[0]==1-2*x
            assert table[-2]>0 and all(t==0 for t in table[1:-2])
            return {'h':j,'quiet':str(table[0]),'moves':rows}
    raise AssertionError("No stop within the stated test window")


def main():
    read=Path(__file__).with_name('readings.json')
    sample=json.loads(read.read_text())['first']
    for t in range(2,50):
        for x in [Q(1,2),Q(1,3),Q(1,4),Q(1,8),Q(3,10)]:
            data=replay(t,x)
            assert sample[t-1]==data['h']
            if t==17:
                print(t,x,data)
    print("240 runs, T=2..49, five initial payments. All agreed with the separate rate census.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    if sys.argv[1:]==['--fixtures']:
        print(json.dumps([replay(t,Q(1,q)) for t in [2,3,16,17,19,35,49] for q in (2,3,4,8)]))
    elif not sys.argv[1:]:
        main()
    else:
        raise SystemExit('Only --fixtures is optional.')
