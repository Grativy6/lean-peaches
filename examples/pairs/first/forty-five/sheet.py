"""Regenerate the finite data used in FortyFive. Python 3.11+, no packages."""
from collections import Counter
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import json
import re
import sys

HOME=Path(__file__).resolve().parent
WIDTHS=(16,377,16982)
TOP=WIDTHS[-1]


def require(ok, note):
    if not ok:
        raise ArithmeticError(note)


def cells():
    l=(HOME/'lean/pinned/Seeds46.lean').read_text().split('def seeds46 :')[1].split('def front46')[0]
    first=[(int(r),int(v)) for r,v in re.findall(r'\((\d+),(\d+)\)',l)]
    q=(HOME/'rocq/pinned/FineCells.v').read_text().split('Definition cells :')[1].split('Definition cell ')[0]
    q=q.replace('6*1024+9','6153').replace('6*1024+452','6596')
    second=[(int(r),int(v)) for r,v in re.findall(r'\((\d+),(\d+)\)',q)]
    require(first==second and len(first)==len({r%512 for r,v in first})==44,'positions')
    require(len({r%256 for r,v in first})==43 and max(v for r,v in first)==16,'coarser list')
    return first


def translated(r,v):
    # Ascending coefficients of 46! S_46(r + 8192 X), divided by 2^(42+v).
    a=[1]
    result=[factorial(46)]
    for j in range(1,47):
        b=[0]*(j+1)
        for p,x in enumerate(a):
            b[p]+=(r-j+1)*x
            b[p+1]+=8192*x
        a=b
        result.append(0)
        for p,x in enumerate(a):
            result[p]+=x*(factorial(46)//factorial(j))
    div=1<<(42+v)
    require(all(c%div==0 for c in result),'factor')
    out=[c//div for c in result]
    require(out[1]%2 and all(c%2==0 for c in out[2:]),'odd slope')
    return out


def lift(r,v):
    # Double the number of known bits. The exact test below rechecks the result.
    a=translated(r,v)
    x,d=a[0]&1,1
    while d<TOP-13:
        d=min(2*d,TOP-13)
        high=1<<d
        mask=high-1
        f=g=0
        for c in reversed(a):
            g=(g*x+f)&mask
            f=(f*x+c)&mask
        x=(x-f*pow(g,-1,high))&mask
    return r+8192*x


def ordinary(n):
    # Count legal subsets directly, with exact division at every step.
    total=term=1
    for j in range(1,47):
        term,rem=divmod(term*(n-j+1),j)
        require(rem==0,'binomial remainder')
        total+=term
    return total


def record(z,w,v):
    n=z%2**w
    s=ordinary(n)
    if w<=377:
        require(s==sum(comb(n,j) for j in range(47)),'direct check')
    bits=s.bit_length()
    zeros=(s&-s).bit_length()-1
    require(zeros>=v+w-13 and s>0,'divisibility')
    if n<=46:
        label='all subsets'
        require(s==2**n,'saturated')
    elif n==93:
        label='known hit'
        require(s==2**92,'halfway')
    else:
        label='between powers'
        require(2**(bits-1)<s<2**bits,'fresh hit')
    return [n.bit_length(),bits,zeros,label]


def row(r,v):
    z=lift(r,v)
    require(z<2**TOP and z%8192==r,'address')
    return dict(cell=r,order=v,tag=r%512,word=hex(z),checks=[record(z,w,v) for w in WIDTHS])


def sheet():
    return [row(r,v) for r,v in cells()]


def canonical(data):
    return json.dumps(data,indent=1)+'\n'


if __name__=='__main__':
    data=sheet()
    content=canonical(data)
    if sys.argv[1:]==['show']:
        sys.stdout.write(content)
    elif len(sys.argv)==1:
        require((HOME/'sheet.json').read_text()==content,'changed table')
        print('PASS exact counts for all 44 cells and three widths.',sha256(content.encode()).hexdigest())
        for j,w in enumerate(WIDTHS):
            print(w,dict(Counter(item['checks'][j][-1] for item in data)))
    else:
        raise ValueError('use no argument or show')
