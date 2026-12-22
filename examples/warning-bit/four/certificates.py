"""Regenerate every table independently of PARI or any numerical library.
Only the Lean-verified equations, not this search, are used in the theorem.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sys

M=2048
W=16384
FIXED=[(-1,2),(3,0),(4,1),(9,0)]


def require(ok,msg):
    if not ok:raise ValueError(msg)


def f(x):
    return x**4-2*x**3+11*x*x+14*x+24


def seeds():
    roots=[0]
    for k in range(30):
        roots=[x+b*(1<<k) for x in roots for b in (0,1) if not f(x+b*(1<<k))%(2<<k)]
    s=sorted({x%(1<<29) for x in roots},key=lambda x:x%4)
    require([x%4 for x in s]==[0,1,2,3] and all(f(x)%(1<<30)==0 for x in s),"seeds")
    return s


def generator(y,a,x):
    require((y-a)%3==0 and f(a)==3*2**(3+a),"base")
    q=a**3+a*a*x+a*x*x+x**3-2*(a*a+a*x+x*x)+11*(a+x)+14
    return f(a)//3+((y-a)//3)*q


def inverse(A):
    # Rows are observations, columns are the six polynomial generators.
    B=[[Fraction(c) for c in row+[int(i==j) for j in range(6)]] for i,row in enumerate(A)]
    for i in range(6):
        pivot=next(j for j in range(i,6) if B[j][i])
        B[i],B[pivot]=B[pivot],B[i]
        B[i]=[x/B[i][i] for x in B[i]]
        for j in range(6):
            if i!=j:
                B[j]=[x-B[j][i]*y for x,y in zip(B[j],B[i])]
    Q=[row[6:] for row in B]
    # Multiply by 1024, then interpret all odd denominators modulo 2048.
    def reduce(x):
        y=1024*x
        return y.numerator*pow(y.denominator,-1,M)%M
    L=[[reduce(x) for x in row] for row in Q]
    for i in range(6):
        for j in range(6):
            require(sum(L[i][k]*A[k][j] for k in range(6))%M==1024*int(i==j),"inverse")
    return L


def branch(s,i,j):
    # 2^28 = 1 modulo 3
    rep=s[i]+(1<<28)*((j-s[i])%3)
    actual=[k for k in range(4) if k!=i]
    G=FIXED+[(rep,j)]
    values=[[generator(y,a,s[k]) for y,a in G]+[2] for k in actual]
    log={pow(25,u,W):u for u in range(M)}
    require(len(log)==M,"period")
    v=[[((r&-r).bit_length()-1) for r in row] for row in values]
    c=[[(x>>t)%W for x,t in zip(row,powers)] for row,powers in zip(values,v)]
    e=[[log[x*x%W] for x in row] for row in c]
    require(0<=min(map(min,v)) and max(map(max,v))<=14,"precision")
    for k in range(3):
        for h in range(6):
            a,b,u,z=values[k][h],v[k][h],c[k][h],e[k][h]
            require(a%(W<<b)==u<<b and u%2==1 and pow(25,z,W)==(u*u)%W,"digit")
    L=inverse(v+e)
    grouped=[[(row[k],row[k+3]) for k in range(3)] for row in L]
    return v,e,c,grouped


def lean(x):
    if isinstance(x,list):return '!['+','.join(lean(v) for v in x)+']'
    if isinstance(x,tuple):return '('+','.join(lean(v) for v in x)+')'
    return str(x)


def main():
    root=Path(__file__).resolve().parent
    s=seeds()
    require(lean(s) in (root/"Roots4.lean").read_text(encoding="utf-8"),"Lean seed mismatch")
    tables=[[branch(s,i,j) for j in range(3)] for i in range(4)]
    text=(root/"Tables.lean").read_text(encoding="utf-8")
    for z,key in enumerate(['vtab','etab','ctab','back']):
        part=text.split('def '+key+' :',1)[1].split(':=',1)[1].split('\n\n',1)[0]
        require(lean([[row[z] for row in ss] for ss in tables])==''.join(part.split()),key)
    low=[]
    for n in range(200):
        m=sum(comb(n,k) for k in range(5))
        require(f(n)==24*m,n)
        if m.bit_count()==1:low.append(n)
    require(low==[0,1,2,3,4,9],"low count")
    print('PASS 4 seeds, 12 branches, 216 local readings and 432 matrix identities')
    print('PASS 200 small rows. Powers at',low,'and a possible overflow only at 9.')
    if "--json" in sys.argv:
        print(json.dumps(dict(seeds=s,certificates=tables)))


if __name__=="__main__":main()
