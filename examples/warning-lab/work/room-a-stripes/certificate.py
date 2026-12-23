"""Finite arithmetic for the loss certificates. Run with Python 3.11+.
No imports from local.py, disks.cpp, or the historical survey.
All divisions here are exact fractions, including the high-precision witness.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sys

K = 1082027908414798
SPLITS = [
    (14,10,7,(10,10,12)),
    (27,10,7,(10,10,11)),
    (29,18,12,(19,19,21)),
    (334,138,8,(13,15,14)),
    (K,138,8,(13,15,14)),
    (K,99,54,(103,104,104)),
]


def require(b,msg):
    if not b:
        raise ValueError(msg)


def order(n):
    require(n!=0,'zero has no finite order')
    z=0
    while n%2==0:
        n//=2
        z+=1
    return z


def valuation(f):
    if not f:
        return None
    return order(f.numerator)-order(f.denominator)


def residue(f,limit):
    if not f:
        return 0
    require(f.denominator%2==1,'nonintegral coefficient')
    return (f.numerator*pow(f.denominator,-1,limit))%limit


def disk(k,a,d,mu):
    N=2**d
    require(0<=a<N,'bad disk')
    # j>mu contributes 0 mod 2^(mu+1) even at a future k.
    # An interior pole other than a contributes strictly above w_a.
    outside=[j for j in range(mu+1) if (a-j)%N]
    shifts={j:d-order(a-j) for j in outside}
    require(all(h>0 for h in shifts.values()),'outside factor')
    v=[Fraction((-2)**a*comb(k,a) if a<=mu else 0)]
    ell=1
    while any(j+ell*shifts[j]<=mu for j in outside):
        v.append(sum((Fraction(N,a-j)**ell*((-2)**j*comb(k,j)) for j in outside),
                     start=Fraction(0)) * (-1)**(ell-1))
        ell+=1
    tail=min((j+ell*shifts[j] for j in outside),default=mu+1)
    require(tail>mu,'tail')
    mod=2**(mu+1)
    coeffs=[residue(c,mod) for c in v]
    require(set(coeffs)<={0,mod//2} and mod//2 in coeffs,'wrong content')
    L=max(j for j,c in enumerate(coeffs) if c)
    # k congruent mod 2^e gives v2(delta w_j) >= e+j-floor(log2 j).
    e=max([0]+[mu+1-j+(j.bit_length()-1)-(0 if j==a else shifts[j])
               for j in range(1,mu+1) if j==a or j in shifts])
    inside=(k-a)//N+1
    return dict(center=a,depth=d,inside=inside,mu=mu,L=L,degree=inside-1+L,
                bits=e,lowCoefficients=coeffs,exactOrdersBeforeTail=[valuation(c) for c in v],
                fromPower=ell,tailFloor=tail)


def split(k,a,d,mu):
    cells=[disk(k,a,d,mu[0]),disk(k,a,d+1,mu[1]),disk(k,a+2**d,d+1,mu[2])]
    parent,left,right=cells
    require(parent['inside']==left['inside']+right['inside'],'pole partition')
    drop=parent['degree']-left['degree']-right['degree']
    require(drop==2,'expected a two-degree loss')
    e=max(c['bits'] for c in cells)
    return dict(k=k,center=a,depth=d,loss=drop,periodBits=e,residue=k%2**e,cells=cells)


def main():
    rows=[split(*args) for args in SPLITS]
    first,second=rows[-2:]
    require((first['center']-second['center'])%2==1,'not disjoint')
    require(first['periodBits']==9 and second['periodBits']==53 and
            second['residue']==K and first['residue']==334,'progressions')
    require(rows[2]['periodBits']==12 and rows[2]['residue']==29,'outside stripe')
    for r in rows:
        print('k',r['k'],'mod 2^'+str(r['periodBits']),'ending',r['center'],'mod 2^'+str(r['depth']),
              'L',tuple(c['L'] for c in r['cells']),'drop',r['loss'])
    data={'arithmetic':'exact finite sums. See RETURN.md for the reduction and lifting proof.',
          'rows':rows}
    out=Path(__file__).resolve().parents[1].parent/'receipt-archives/2026-12-22-room-a-stripes/certificates.json'
    if sys.argv[1:]==['--record']:
        with out.open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
    elif out.exists():
        require(json.loads(out.read_bytes())==data,'receipt mismatch')


if __name__=='__main__':main()
