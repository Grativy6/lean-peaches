"""Finite cross-checks only. No external arithmetic library is needed."""
from collections import Counter
from pathlib import Path
from math import comb
import json,sys

def need(c,*why):
    if not c:raise ValueError(why)

def count(n,k):
    t=s=1
    for j in range(1,min(n,k)+1):
        t=t*(n+1-j)//j
        s+=t
    return s

def zeros(a):
    need(a>0,a)
    return (a&-a).bit_length()-1

def collect(k,B,cap=8000):
    # B is a finite search depth. Bound the size even on an inconclusive job.
    m=k.bit_length()-1
    seen=0
    good=True
    roots=[]
    def branch(r,a):
        nonlocal seen,good
        if seen>=cap:
            good=False
            return
        seen+=1
        h=1<<(m+a)
        x=count(r,k)
        z=zeros(count(r+h,k)-x)
        if x%(1<<min(z,2*a+2,B)):return
        if a<=z<=2*a and z<=B:
            roots.append([r,a,z])
        elif a>=B:good=False
        else:
            branch(r,a+1)
            branch(r+h,a+1)
    for r in range(1<<m):branch(r,0)
    return good,roots,seen

def gap_checks():
    trials=0
    for k in list(range(16,1025))+[2**100+17,10**1000]:
        w=k*(k.bit_length()+2)
        c=w-k
        Q=(3*w+4)*2*k
        T=Q+2*w+2
        U=33*k*w
        H=(16*k+1)*((c+2)*(16*k+2)+2)+1
        K=(13*k+1)*(c+2)+2
        V=8*K
        L=(7*K)//2
        d=13*k
        need(T<=U<V,'threshold')
        need((16*k+38)*U+3*(16*k+1)+H < 27*(k-1)*U,'cheap')
        need((L+K)*k*20<2*L*(d+1),'fixed box')
        need(d+2*(L+1)+2*(d.bit_length()+2)*d+3<=V,'Wronskian')
        for u in [V,V+1,2*V]:
            for v in [(k-1)*u,4*k*u-1,4*k*u,4*k*u+1,21*u*(4*k//21+1)-1,10000*k*u]:
                if v<4*k*u:
                    m=20
                    r=1
                    exp=d*(u+3)+(L+1)+v+1
                else:
                    t=v//(21*u)
                    need(t>=3 and k+1<=7*t,'ratio')
                    m=32*t
                    r=2*t+k+1
                    exp=(16*k+1)*t*(u+3)+H*t+v+1
                need(exp<min(k*v-c,(k-1)*u*(m-r)),'value',k,u,v)
                trials+=1
    print("PASS",trials,"paired-value inequalities including the switch, k=16..1024 and two larger checks")

def user_data():
    rows={}
    for k,B in [(16,1),(18,12),(20,10)]:
        ok,S,size=collect(k,B)
        need(ok and len(S)==k,'branches',k)
        low=k.bit_length()-1
        candidates=[x for x in range(1<<(low+B)) if count(x,k)%(1<<B)==0]
        need(len(candidates)=={16:16,18:168,20:112}[k],k)
        for x in candidates:
            need(sum(x%(1<<(low+a))==r for r,a,v in S)==1,x,k)
        w=next(w for w in range(16) if all(r%(1<<min(w,low+a,low+b))!=t%(1<<min(w,low+a,low+b))
            for r,a,v in S for t,b,u in S if r!=t))
        need(w=={16:4,18:8,20:8}[k],w)
        rows[k]=S
        print('PASS k',k,'starting rows',len(candidates),'branches',len(S),'minimum separating suffix for full classes',w)
    return rows

def check_slots():
    buckets=Counter()
    passed=[]
    lines=Path(__file__).with_name("positions.txt").read_text().splitlines()
    for l in lines:
        r,a,j,b,x,A,B=map(int,l.split())
        if b<=32 and x<=20:buckets['saturated']+=1
        elif b<=32 and x==41:buckets['half']+=1
        elif count(A,20)%131071 in [2**t for t in range(17)]:
            need(b<=32 and A==x%131071 and B==x%127,'small')
            n=sum(comb(x,j) for j in range(21))
            passed.append((x,n%131071,n%127,zeros(n),n.bit_length()))
            buckets['second']+=1
        else:buckets['first']+=1
    need(sorted(passed)==[(131085,16384,0,14,279),(3014674,64,37,24,370)],passed)
    print('PASS 20-swap position classifications',dict(buckets),passed)

def diagnostic():
    # Explorer only, never used to discharge a Lean premise.
    gaps=[];undecided=[]
    for k in range(2,129):
        ok,S,seen=collect(k,32)
        if not ok:undecided.append(k)
        elif len(S)!=k:gaps.append((k,len(S)))
    print('Finite branch sample through 128, different counts',gaps,'unresolved at 32 bits or 8000 nodes',undecided)
    for k in undecided:
        ok,S,seen=collect(k,48,64000)
        print('Second budget',k,'complete',ok,'branches',len(S),'nodes',seen,'maximum required precision',max((v for _,_,v in S),default=0))

if __name__=='__main__':
    table=user_data()
    gap_checks()
    check_slots()
    diagnostic()
    if '--json' in sys.argv:
        with Path('seeds.json').open('x') as out:json.dump(table,out);out.write('\n')
