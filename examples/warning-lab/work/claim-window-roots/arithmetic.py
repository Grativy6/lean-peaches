"""Finite controls, all independent of Lean tactics. Python 3.11+."""
from collections import Counter
from pathlib import Path
from math import comb

base=Path(__file__).resolve().parent
def need(a,*msg):
    if not a:raise ValueError(msg)

def rows(name):
    return [tuple(map(int,line.split())) for line in (base/name).read_text().splitlines()]

def budget(k):
    log=k.bit_length()-1
    price=k*(log+2)
    q=2*k*(3*(price+k)+4)
    threshold=q+2*(price+k)+2
    D=13*k
    K=(D+1)*(2*log+5)+2
    W=D+2*((7*K)//2+1)+2*D*(D.bit_length()+2)+3
    old=8*((D+1)*(price+2)+2)
    return max(threshold,8*K,W),threshold,old

def control(k,B=63):
    # A short independent recurrence with full Python integers. No
    # inversion or truncation in computing either value or slope.
    m=k.bit_length()-1
    def count(n):
        if n<=k:return 1<<n
        t=u=1
        for j in range(1,k+1):
            t=t*(n+1-j)//j
            u+=t
        return u
    stack=[(r,0,count(r)) for r in range(1<<m)]
    total=0
    entries=[]
    while stack:
        r,a,c=stack.pop()
        total+=1
        need(total<=2000000,k,'unresolved')
        l=r+(1<<(m+a))
        b=count(l)
        d=((b-c)&-(b-c)).bit_length()-1
        if c%(1<<min(B,2*a+2,d)):continue
        if a<=d<=2*a and d<=B:
            entries.append((r,a,d))
            continue
        need(a<B,k,r,a)
        stack.extend([(r,a+1,c),(l,a+1,b)])
    return (k,len(entries),total,0,max(v for r,a,v in entries)),entries

def survey():
    c=rows('census.txt')
    need([x[0] for x in c]==list(range(2,2049)),'range')
    diff=[]
    for k,n,steps,failed,height in c:
        need(steps>0 and failed==0 and height<=63 and k-n in (0,2),'incomplete',k)
        if k!=n:diff.append(k)
    mistakes=[k for k,n,*_ in c if (n<k)!=(k%32 in (14,27))]
    need(len(diff)==127 and mistakes==[29,59,590,955,1012,1053,1083,1979,2036],'survey')
    d=rows('discriminants.txt')
    need([k for k,*_ in d]==list(range(2,257)),'discriminants')
    for k,b,t in d:
        need(t in (1,3,5,7) and ((b%2==1 or t!=1)==(k in diff)),'discriminant',k)
    print('PASS 2047 complete finite observations, 127 drops and 9 deviations',mistakes)
    print('PASS 255 discriminant comparisons. Odd valuation among them:',[k for k,b,t in d if b%2])
    for k in list(range(2,129))+[142,155,206,251,256,590]:
        record,_=control(k)
        need(record==c[k-2],k,record,c[k-2])
    print('PASS full integer recurrence at 133 allowances, including 590')
    for k in list(range(16,2049))+[10**30+137]:
        new,threshold,old=budget(k)
        need(new<=old and new<=14*k*k*(k.bit_length()+2),'cost',k)
        need((threshold==new)==(k>=35),'switch',k)
    need(budget(46)==(102674,102674,1552624),'value')
    print('PASS threshold comparisons, boundary 34/35 and 46')

def positions():
    _,branches=control(46,16)
    arr=rows('positions.txt')
    need(sum(1<<(v-a) for r,a,v in branches)==1224,'positions')
    expected={(r,a,j) for r,a,v in branches for j in range(17)}
    need(len(arr)==748 and {(r,a,j) for r,a,j,*_ in arr}==expected,'coverage')
    group=Counter()
    for r,a,j,b,low,u,w in arr:
        if b<=32:
            need(u==low%131071 and w==low%127,'small residue')
            if low<=46:group['saturated']+=1;continue
            if low==93:group['hit']+=1;continue
        rem=sum(comb(u,j) for j in range(47))%131071
        need(rem not in [1<<i for i in range(17)],'surprise',r,j,u,rem)
        group['excluded']+=1
    need(group=={'saturated':156,'hit':6,'excluded':586},group)
    print('PASS 748 positions across 44 branches',dict(group))
    need(sum(comb(93,i) for i in range(47))==1<<92,'halfway')

if __name__=='__main__':
    survey()
    positions()
