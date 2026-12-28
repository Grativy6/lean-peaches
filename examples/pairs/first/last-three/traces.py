"""Find real quadratic factors by an exact polynomial certificate.

Given the trial trace s, divide by X²-sX+p symbolically. Form a matrix
whose rows are multiples of the two remainders, now polynomials in p.
The determinant suggests the trace equation. The first two cofactors
suggest p as a rational function of s. Rocq checks the polynomial
identities and interval conditions directly, independently of this search.
"""
from pathlib import Path
import sys
from extract import definition,ROCQ,require
from math import factorial,gcd,comb
from fractions import Fraction as F

poly=[
 [24,14,11,-2,1],
 [720,444,304,-75,55,-9,1],
 [40320,25584,15980,-4340,3969,-1064,210,-20,1]]
def trim(t):
    p=list(t)
    while p and not p[-1]:p.pop()
    return p
def add(p,q):
    out=list(p)+[0]*max(0,len(q)-len(p))
    for i,x in enumerate(q):out[i]+=x
    return trim(out)
def mul(p,q):
    out=[0]*max(0,len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return trim(out)
def value(p,x):
    s=0
    for i in reversed(p):s=s*x+i
    return s
def det(xs):
    n=len(xs);rows=[x[:]for x in xs];div=1;sign=1
    for k in range(n-1):
        idx=next((i for i in range(k,n) if rows[i][k]),None)
        if idx is None:return 0
        if idx!=k:rows[k],rows[idx]=rows[idx],rows[k];sign*=-1
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=rows[k][k]*rows[i][j]-rows[i][k]*rows[k][j]
                assert num%div==0
                rows[i][j]=num//div
        div=rows[k][k]
    return rows[-1][-1]*sign
def sample(p,s):
    a,b=[],[]
    for v in reversed(p):
        a,b=add([v],mul([0,-1],b)),add(a,mul([s],b))
    k=len(p)//2
    n=2*k-1
    M=[[0]*j+row+[0]*(n-j-len(row))for row,c in [(a,k-1),(b,k)]for j in range(c)]
    def minor(i,j):return (-1)**(i+j)*det([row[:j]+row[j+1:]for z,row in enumerate(M) if z!=i])
    return det(M),minor(0,0),minor(0,1)
def interpolate(row):
    v=list(row)
    r=[];fac=[1];d=0
    while any(v):
        unit,rem=divmod(v[0],factorial(d));assert rem==0
        r=add(r,mul(fac,[unit]))
        fac=mul(fac,[-d,1])
        v=[y-x for x,y in zip(v,v[1:])]
        d+=1
    return r
def coefficients(p):
    E,D,T=[interpolate(v) for v in zip(*(sample(p,s)for s in range(70)))]
    g=gcd(*D,*T)
    return E,[x//g for x in D],[x//g for x in T]
def shifted(H,i,B):
    return [sum(h*comb(t,k)*i**(t-k)*B**(len(H)-1-t) for t,h in enumerate(H) if t>=k)for k in range(len(H))]
def ranges(E,D,T,B):
    H=add(mul([4],T),mul([0,0,-1],D))
    for i in range(-40*B,40*B):
        if value(E,F(i,B))*value(E,F(i+1,B))>=0:continue
        h,r=shifted(H,i,B),shifted(D,i,B)
        good=(h[0]*r[0]>0 and abs(h[0])>sum(map(abs,h[1:])) and abs(r[0])>sum(map(abs,r[1:])))
        yield i,good

def remainder(a,f):
    r=trim(a)
    while len(r)>=len(f):
        v=r[-1]
        r=add(r,mul([0]*(len(r)-len(f))+[-v],f))
    return r


def recheck(p,e,d,t):
    # A separate one-coefficient recurrence. Keep scaled remainders
    # with one factor of the denominator for each step.
    a,b,q=[],[],[1]
    for v in reversed(p):
        q=mul(d,q)
        a,b=add(mul([v],q),mul(mul([-1],t),b)),mul(d,add(a,[0]+b))
    require(not remainder(a,e) and not remainder(b,e),'not a quadratic factor')


def emit():
    header="""(* Quadratics proposed by traces.py. E is monic with its leading
   coefficient omitted. The intervals have endpoints i/16 and (i+1)/16. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.
"""
    out=[header]
    for p in poly:
        E,D,T=coefficients(p)
        k=len(p)-1
        if E[-1]==-1:E=[-v for v in E]
        require(E[-1]==1 and len(E)-1==k*(k-1)//2,'trace degree')
        recheck(p,E,D,T)
        found=[a for a,good in ranges(E,D,T,16) if good]
        require(len(found)==k//2 and all(a+1<b for a,b in zip(found,found[1:])),'intervals')
        for name,cs in [('equation',E[:-1]),('den',D),('num',T),('starts',found)]:
            out.append(definition(name+str(k),'list Z',cs))
    return '\n'.join(out)


def check():
    require(emit()==(ROCQ/'TraceData.v').read_text(),'changed trace certificates')
    print('PASS three monic trace equations, six clearing polynomials and nine intervals.')


if __name__=='__main__':
    if sys.argv[1:]==['show']:sys.stdout.write(emit())
    elif len(sys.argv)==1:check()
    else:raise ValueError('use show for the witness or no argument to check it')
