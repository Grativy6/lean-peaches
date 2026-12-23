"""Recompute the examples with integers, including a full period at the first stable depth."""
from math import factorial,comb
from pathlib import Path
import sys,json

HERE=Path(__file__).resolve().parent
INPUTS=[[3,1,0,6,17,12,[0,7,15]],[16,15,11,0,16,0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]],[17,15,11,5,64,21,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,31]],[18,16,12,10,168,36,[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,26,37,165]],[20,18,14,9,112,44,[0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,41,146]],[22,19,15,7,180,64,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,42,45]],[42,39,34,10,624,120,[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,35,36,37,38,39,40,41,42,58,85,165]],[137,134,127,13,2816,351,[0,1,2,3,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,132,133,134,135,136,137,255,275,389,391,1156,2146]]]
def need(ok,question):
    if not ok:raise ArithmeticError(question)

def v(n):
    if not n:raise ValueError("zero")
    return (n & -n).bit_length()-1

def ways(n,k):return sum(comb(n,j) for j in range(k+1))

def period_counts(k,m,t):
    # S_j(n+1) = S_j(n) + S_{j-1}(n). One guard bit prevents inter-column carries.
    W=t+1
    unit=sum(1<<(W*j) for j in range(k+1))
    mask=unit*((1<<t)-1)
    state=unit&mask
    height=m+t
    counts=[0]*(t+1)
    hist=[0]*(1<<t)
    through=[1<<(m+i) for i in range(t+1)]
    split=[0,0,0] # first extension both ways, both to zero, both to one
    first=bytearray(1<<max(0,height-1))
    for n in range(1<<height):
        z=state>>(k*W)
        if n<k+6 or n in [325,982,5123,77264,(1<<height)-1]:
            need(z==ways(n,k)%(1<<t),("direct",k,n))
        hist[z]+=1
        for b in range(t,max(-1,n.bit_length()-m-1),-1):
            if n<through[b] and z%(1<<b)==0:counts[b]+=1
        if t:
            if n<len(first):
                if z%(1<<(t-1))==0:first[n]=1+int(z==0)
            elif first[n-len(first)]:
                need(z%(1<<(t-1))==0,("period",k,n))
                s=first[n-len(first)]
                split[0 if s!=1+int(z==0) else s]+=1
        state=(state+(state<<W))&mask
    if t:
        need(sum(split)==counts[t-1] and split[0]+2*split[2]==hist[0] and
             split[0]+2*split[1]==hist[1<<(t-1)],("pair totals",k))
    return counts,[hist[0],hist[1<<(t-1)] if t else None],split

def catalog(k,w,a,t,total,cost,centers):
    m=k.bit_length()-1
    need(w==v(factorial(k)) and w==a+m and len(set(centers))==len(centers)==k,"scale")
    digits=[int(b) for b in bin(k)[3:]]
    nodes=[]
    full=[ways(i,k) for i in centers]
    for pos,i in enumerate(centers):
        common=[v(i-j) for j in centers if i!=j]
        d=max(common)+1
        V=sum(common)
        bill=V+d-w
        need(a<=V and 0<=i<2**d and 0<=bill<=v(full[pos]),(k,i))
        need((bill==0)==(ways(i,k-(1<<m))%2==1),("free address",k,i))
        need(v(ways(i+2**d,k)-full[pos])==bill,("response",k,i))
        nodes.append(dict(i=i,d=d,V=V,bill=bill,positions=1<<(V-a)))
    need(sum(n['bill'] for n in nodes)==cost and max(n['bill'] for n in nodes)==t,"bill")
    need(sum(n['positions'] for n in nodes)==total,"volume")
    need(sum(n['bill']==0 for n in nodes)==1<<digits.count(0),"free")
    # A concrete monotone alternative for each positive bill, fixing all other t-bit readings.
    alts=0
    for u in nodes:
        if not u['bill']:continue
        H=w+t
        A=1<<H
        need(A>=max(centers) and H>=u['d'],"shift")
        def delta(n):
            raw=1<<(u['d']-1)
            for j in centers:
                if j!=u['i']:raw=raw*(n+A-j)%A
            need(raw%(1<<w)==0,("division",k,n))
            return raw>>w
        for j in centers:
            if j!=u['i']:need(delta(j)==0,("other",j))
        for j in [u['i'],u['i']+2**u['d'],u['i']+9*(2**u['d'])]:
            need(v(ways(j,k)+delta(j))==u['bill']-1,("gap",k,j))
        alts+=1
    counts,ends,split=period_counts(k,m,t)
    need(counts[-1]==total and all(x<total for x in counts[:-1]),"start")
    if t:need(split[0]==1<<digits.count(0),"mixed")
    if k==137:
        need(counts[-2]==2560 and ends==[2816,2304] and split==[32,1136,1392],"fork")
        need(sum(n['d'] for n in nodes)==997,"addresses")
    print(k,"counts",counts,"step",ends,"mixed, both to one, both to zero",split,"tested changes",alts,flush=True)
    return dict(k=k,w=w,m=m,a=a,t=t,counts=counts,totals=ends,split=split,cost=cost,
        rows=nodes,free=1<<digits.count(0),copies=total,labels=sum(n['d'] for n in nodes))

def large():
    import re
    proposed=(HERE/'prior'/'All137.lean').read_text().split('def proposed : List ℕ := [',1)[1].split(']',1)[0]
    rs=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',proposed)]
    need(len(rs)==len(set(rs))==137,"members")
    short=[]
    for i in rs:
        d=[v(i-j) for j in rs if i!=j]
        short.append(i%(2<<max(d)))
        need(v(ways(i,137))>=274,"precision")
        need(273<=408-sum(d)<=281,"depth")
    need(sorted(short)==INPUTS[-1][-1],"shortened rows")
    need((41+(1<<41))%64==41 and v(ways(41+(1<<41),20))>=41 and
         ways(41+(1<<41),20).bit_count()>1,"false lead")
    print('PASS 137 long witnesses, shortened table, 20-swap false lead')

if __name__=='__main__':
    large()
    data=[catalog(*x) for x in INPUTS]
    target=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'cells.json'
    raw=(json.dumps(data,indent=1)+'\n').encode()
    if not target.exists():
        with target.open('xb') as out:out.write(raw)
    need(target.read_bytes()==raw,'different table')
    print('PASS',len(data),'tables,',sum(1<<(d['m']+d['t']) for d in data),'rows in complete periods')
