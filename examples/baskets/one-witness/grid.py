"""Integer geometry and order of selected decimal cuts on the original sunflower arc."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json,hashlib
here=Path(__file__).resolve().parent
kit=here.parent
stems=dict(enumerate('every-square same-point one-motion five-or-more sixth-point'.split(),83))
G=2000000
H=(290,-1623,-245,-198825,274110,-131857839)
EARLY=(-284039262010000,-1070470000000000,-25440000000000000,
       5562384214312451800,-16143578182700000000,-5778266635398730000881)
LATE=(-217965913270000,-2625740000000000,-36910000000000000,
      7903944368324118600,-23137869563400000000,-8435200618331819340687)
L,R=1688076732,1690286444
B,T=-173241302,-172337454
if not __debug__:raise SystemExit('Keep Python checks enabled')
def need(v,t):
    if not v:raise ValueError(t)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pack(x):return json.dumps(x,sort_keys=True,ensure_ascii=True,separators=(',',':'))
def read(p):return json.loads(p.read_bytes())
def value(c,i,j,g=G):
    a,b,h,d,e,f=c
    return a*i*i+b*i*j+h*j*j+d*i*g+e*j*g+f*g*g
def root(j):
    a,b,h,d,e,f=H
    b=b*j+d*G
    z=(h*j+e*G)*j+f*G*G
    return (isqrt(b*b-4*a*z)-b)//(2*a)
def digits(i):
    n=6
    while i%10==0 and n>0:
        n-=1;i//=10
    return n if i%2 else 7
def label(n):return 'extra'if n==7 else str(n)
def scan():
    misses=[];bounds={};candidates=[]
    for y in range(B+1,T+1):
        r=root(y)
        need(value(H,r,y)<0<value(H,r+1,y),'bracket')
        dy=digits(y)
        for x,side in ((r,-1),(r+1,1)):
            if not L<x<=R:continue
            dx=digits(x)
            branch='extra' if dx==7 or dy==7 else 'equal'if dx==dy else'mixed'
            for n,C in enumerate([EARLY,LATE]):
                v=side*value(C,x,y)
                if v<=0:misses.append([n,x,y,side,dx,dy,branch,v])
                key=f'{n} {branch} {side}'
                if key not in bounds or v<bounds[key][0]:bounds[key]=[v,x,y,dx,dy]
                if v<10000000*G*G:candidates.append([n,x,y,side,dx,dy,v])
    return dict(misses=misses,bounds=bounds,candidates=candidates)
if __name__=='__main__':print(pack(scan()))
