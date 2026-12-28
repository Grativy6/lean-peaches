"""Produce one sextic partner per residue. Standard library only.

The derived array is a witness. The separate Rocq proof multiplies the
two polynomials and checks every coefficient, with no sampling of u.
"""
from pathlib import Path
from math import comb
import sys
from extract import read,require,ROCQ,definition

F=[720,444,304,-75,55,-9,1]


def divided(n):
    # Q(n,X)=(F(n)-F(X))/(n-X)
    out=[1]
    for a in F[-2:0:-1]:
        out=[a+n*out[0]]+out
    return out


def mul(a,b):
    out=[0]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    while len(out)>6:
        lead=out.pop()
        for j,u in enumerate(F[:-1]):out[len(out)-6+j]-=lead*u
    return out


def half_product(row,t):
    a,c,h=row[:3]
    r=mul(mul([a,-1],[c,-1]),divided(h))
    out=[]
    for j in range(6):
        # Coefficient of u^j in Q(t+15u,X), ascending powers of X.
        q=[sum(v*(t**(m-k-j))*comb(m-k,j)*15**j
             for m,v in enumerate(F[1:]) if m>=k+j) for k in range(6)]
        f=mul(q,r)
        require(all(x%675==0 for x in f),'inexact first division')
        out.append([x//675 for x in f])
    return out


def square(A):
    out=[[0]*6 for _ in range(2*len(A)-1)]
    for i,x in enumerate(A):
        for j,y in enumerate(A):
            for k,c in enumerate(mul(x,y)):out[i+j][k]+=c
    return out


def make(t,row):
    q=square(square(half_product(row,t)))
    require(675**4*81==45**8 and len(q)==21,'scale')
    # Only the first and third coefficients might be non-integral after
    # division by 81. Change to the same integer-valued basis as the sender.
    for j in range(6):
        q[1][j]+=q[3][j]
        q[3][j]*=3
    require(all(c%81==0 for a in q for c in a),'inexact second division')
    return [[c//81 for c in a] for a in q]


def generate():
    rows=read('Generators6','patch')
    require(len(rows)==15 and all(len(v)==11 for v in rows),'unexpected patch dimensions')
    Y=[make(t,row) for t,row in enumerate(rows)]
    head="""(* Generated with sextic.py. Each inner list is in ascending X order.
   Index 3 of the middle list multiplies (u^3-u)/3. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
Open Scope Z_scope.
"""
    return head+definition('return6','list (list (list Z))',Y)


def check():
    require(generate()==(ROCQ/'Return6.v').read_text(),'Rocq witness changed')
    print('PASS 15 sextic partners, 21 blocks of 6 integer coefficients each.')


if __name__=='__main__':
    if sys.argv[1:]==['show']:sys.stdout.write(generate())
    elif len(sys.argv)==1:check()
    else:raise ValueError('use show for the witness or no argument to check it')
