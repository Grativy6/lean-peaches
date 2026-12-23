"""Independent integer checks of the plotted counts and the final split over each full period."""
from pathlib import Path
from math import comb
import json

def check(ok,why):
    if not ok:raise ValueError(why)

def raw(k,n):
    return sum(comb(n,i) for i in range(k+1))

def examine(data):
    k=data['k']
    m=k.bit_length()-1
    t=max(data['L'],data['G'])
    expected=[sum(r) for r in data['series']]
    p=1<<(m+t)
    got=[0]*(t+1)
    # Each lane holds a partial binomial sum mod 2^t. Guard bits stop carries between lanes.
    width=t+1
    unit=sum(1<<(width*j) for j in range(k+1))
    mask=unit*((1<<t)-1)
    shift=width*k
    state=unit
    right=0
    samples=set(range(k+8))|{p//2-1,p//2,p-1,138,4114,2*k+1}
    for n in range(p):
        v=state>>shift
        if n in samples:check(v==raw(k,n)%(1<<t),('Pascal',k,n))
        if v==1<<(t-1):right+=1
        # Count directly in the initial block of each width. Only rows within
        # its range and with enough trailing zeroes contribute.
        lo=n.bit_length()-m
        hi=(v&-v).bit_length()-1 if v else t
        if lo<=hi:
            for b in range(max(0,lo),hi+1):got[b]+=1
        state=(state+(state<<width))&mask
    check(got==expected[:t+1],('counts',k,got,expected))
    check(right==2*got[-2]-got[-1],('other side',k,right))
    check(got[-1]!=got[-2] and got[-1]==data['C'],('edge',k))
    check(expected[t:]==[got[-1]]*3,('plateau',k))
    c,d,M,r=[data[x] for x in ('c','d','M','t')]
    # Exercise both sides of each longest matching ending, including large rows.
    for j in list(range(256))+[2**50-1,2**80,2**98+3]:
        n=c%(1<<d)+(j<<d)
        z=raw(k,n)
        v=(z&-z).bit_length()-1
        check(v<=r,('ceiling',k,n))
        for b in range(r+2):
            check((v>=b)==(b<=r and (n-c)%(1<<((b+M+1)//2))==0),('class',k,n,b))
    if k in [14,29]:
        for b in range(data['L'],t+3):
            check(data['series'][b]==[data['C'],1<<(1+b//2) if b<t else 0],('excess',k,b))
    print(k,p,'rows',got,'other side',right,flush=True)
    return p

if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('cells.json').read_text())
    check([x['k'] for x in rows]==[14,29,46,27,91,123],'selection')
    print('PASS',sum(map(examine,rows)),'rows and',259*len(rows),'direct checks inside the six residue classes')
