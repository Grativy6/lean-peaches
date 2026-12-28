"""Five surviving instruments. Solve the original monomial equations over the rationals."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import json
from compare import run,sha,stream
HOME=Path(__file__).resolve().parent
# Coordinates multiplied by 80, in order B,D,C,E,U.
fixed=((180,180,0),(160,160,80),(288,0,144),(320,80,-80),(304,40,32))
goal=(0,0,720)

def chord(j):
    return (180-j,180-j,4*j)

def mon(p):
    x,y,z=p
    return (x*x,y*y,z*z,x*y,x*z,y*z)

@cache
def transfer(points):
    # Normalize integer rows by the gcd along the way. Do not use the chord rules.
    from math import gcd
    n=len(points)
    table=[list(r)for r in zip(*(mon(p) for p in (*points,goal)))]
    row=0
    for i in range(n):
        j=next((j for j in range(row,len(table)) if table[j][i]),None)
        if j is None:continue
        table[row],table[j]=table[j],table[row]
        pivot=table[row]
        for h,other in enumerate(table):
            if h==row or not other[i]:continue
            tmp=[pivot[i]*a-other[i]*b for a,b in zip(other,pivot)]
            g=gcd(*tmp) or 1
            table[h]=[u//g for u in tmp]
        row+=1
    if any(t[-1]for t in table[row:]):return None
    if row==n:
        values=[F(s[-1],s[i])for i,s in enumerate(table[:n])]
        for *coeff,v in zip(*(mon(p)for p in (*points,goal))):
            assert sum(a*b for a,b in zip(values,coeff))==v
        return sum(map(abs,values))
    # A shortest signed representation exists on an independent subset.
    possibilities=(transfer(points[:j]+points[j+1:])for j in range(n))
    return min((c for c in possibilities if c is not None),default=None)

def fee(p,omitted):
    kept=tuple(sorted(set(v for i,v in enumerate(p) if i not in omitted)))
    assert len(kept)<=5
    result=transfer(kept)
    return (0,0) if result is None else (result.numerator,result.denominator)

def grids():
    # The necessary gap inequality at price 1154 leaves only this thin band.
    for n in range(1,3396):
        count=beat=0
        for h in range((576*n+1152)//1153,577*n//1153+1):
            a=18*n*(9*n-h)
            b=18*n+1153*h
            c=1153*h*(n-h)-144*n*n
            d=1153*h-16*n
            assert d>0
            for i in range((a+b-1)//b,c//d+1):
                j=i+h
                assert 0<i<j<n
                r=1+max(F(18*n*(9*n-j),i*h),F(16*n*(9*n-i),h*(n-j)))
                assert r<=1154
                count+=1
                beat+=int(r<1154)
                yield 3,n,i,j,0,r.numerator,r.denominator
        yield 2,n,0,0,0,count,beat

def build():
    for x in range(40,91):
        for y in range(-5,46):
            z=180-2*x-2*y
            if 2*(x*x+y*y+z*z)>180*x:continue
            panel=fixed+((4*x,4*y,4*z),)
            for k in range(6):
                yield 0,x,y,k,0,*fee(panel,(k,))
    for i in range(21):
        for j in range(i,21):
            panel=fixed+(chord(i),chord(j))
            for a,b in combinations(range(7),2):
                yield 1,i,j,a,b,*fee(panel,(a,b))
    yield from grids()

def control(rows):
    assert (HOME/'results/rows.txt').read_bytes()==stream(rows)
    for path,expected in json.loads((HOME/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((HOME/path).read_bytes())==expected
    fees=defaultdict(list)
    hits=[];strict=[]
    for kind,i,j,a,b,c,d in rows:
        if kind<2: fees[kind,i,j].append(F(c,d) if d else None)
        if kind==2:
            if c:hits.append(i)
            if d:strict.append(i)
    ok={k:max(f)for k,f in fees.items()if None not in f}
    assert all(len(f)==(6 if k[0]==0 else 21)for k,f in fees.items())
    assert {k[1:] for k in ok if not k[0]}=={(i,i) for i in range(41,45)}
    assert {k[1:] for k in ok if k[0]}==set(combinations(range(1,20),2))
    assert hits[0]==1153 and strict[0]==3395
    assert (3,1153,297,873,0,1154,1) in rows
    assert (3,3395,874,2571,0,201708781,174791) in rows
    assert 1154-F(201708781,174791)==F(33,174791)
    assert fees[0,90,0]==[None]*5+[F(493,5)]
    assert min(v for (g,*_),v in ok.items() if g==1)==1189
    print('PASS 1181 positions with six loss choices, 231 pairs with 21 double losses each.')
    print('Robust single replacements at plane twentieths',[(key[1:],str(v)) for key,v in ok.items()if key[0]==0])
    print('Finite seven-meter designs',sum(k[0]==1 for k in ok),'best at chord twentieths',[(k[1:],str(v))for k,v in ok.items()if k[0]==1 and v==1189])
    print('First denominators, meet and beat',hits[0],strict[0],'threshold gap',F(33,174791))
    print('All accepted common-denominator designs up to 3395')
    for line in rows:
        if line[0]==3:print(*line[1:])

spec=dict(run='Room A · #003 × #057 · The spare meter',date='27 Dec 2026',
 question='How far can the target move if a reading is missing, or if one unmarked reading is arbitrary?',
 scope='Five fixed meters B,C,D,E,U. One movable meter for one loss, two for one unmarked fault. Unit error on every good reading. Positions chosen before the fault.',
 python='Solve transfer equations on surviving sites using the original six monomials. For grids, narrow the possible gaps and intersect two integer intervals.',
 rust='Recover through the intersection of two chords. For grids, try every left tick and maximize a concave slack over right ticks.',
 shared='Same fixed quadratic, allowed locations, labelled slots, common denominator convention and interpretation of the two budget tests.',
 finding='15,337 identical rows. The smallest common grid meeting 1154 costs 1153 divisions. Beating it takes 3395.',
 breakdown='7,086 individual losses, 4,851 double losses, 3,395 totals and five qualifying designs. Multiples count as grids in their own right.',
 limits='The finite readers do not optimize over real placements. Both proof assistants verify the continuous thresholds and the five-grid list.',
 receipt='python3 -B check.py · results/rows.txt · results/Comparison.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
