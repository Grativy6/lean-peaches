"""Direct arithmetic by weight, plus exhaustive scans of the reported ranges."""
from math import comb,factorial,lcm,gcd
from functools import cache
from collections import defaultdict


@cache
def s(k,n):
    return sum(comb(n,i)for i in range(k+1))


def z(u):
    assert u>0
    j=0
    while u%2==0:
        j+=1
        u//=2
    return j


def hit(k,n):
    t=s(k,n)
    return (t-1+int(n>k)).bit_length()-(t-1).bit_length()


def cases(i):
    if i==9:return [(0,x)for x in range(1,4096,2)]+[(1,x)for x in range(257,1210370,256)]
    if i==10:return [(x,)for x in range(53,704,64)]
    if i==81:return [(k,n)for k in range(1,33) for n in range(3*k+5)]
    if i==82:return [(k,c)for k in range(3,64,2)for c in range(1,13)]
    if i==83:return [(k,n)for k,e in [(2,90),(3,23)] for n in range(k+1,e+1)]
    if i==84:return [(d,r)for d in range(10)for r in range(1<<d)]
    if i==85:return [(n,)for n in range(8192)]
    if i==86:return [(k,b,h)for k in (2,3)for b in range(8)for h in range(33)]
    raise ValueError(i)


def solve(i,q):
    if i==9:
        _,x=q
        t=s(17,16*x-1)
        return [t*(factorial(17)>>15)%(1<<25),min(z(t),25),int(1<x<=765765),int(x>1 and 765765%x==0)]
    if i==10:
        b,=q
        x,r=divmod(45045,b)
        if r or x%128!=65:return [-1,-1,-1,0]
        n=16*x-1
        val=z(s(15,n))
        return [x,n,min(val,30),int(val>=30)]
    if i==81:
        k,n=q
        return [s(k,n),hit(k,n),int(n<=3*(k+1))]
    if i==82:
        k,c=q
        least=lcm(*range(1,k+1))
        a=2*(k+1)
        return [a,a//gcd(least,a),int(least*c%a==0),int('0'not in bin(k)[2:])]
    if i==83:
        k,u=q
        end={2:90,3:23}[k]
        b=(s(k,u)-1).bit_length()
        land=next(n for n in range(u,end+1)if s(k,n)%(1<<b)==0)
        first=next(n for n in range(u,end+1)if hit(k,n))
        return [b,land,s(k,land),hit(k,land),first]
    if i==84:
        d,r=q
        samples=[s(3,r+j*(1<<d))for j in range(4)]
        v=[z(t)for t in samples]
        pairs=[n for t,a in zip(samples,v)for n in (a,int(t==1<<a))]
        return pairs+[int(v[0]==v[1] and len(set(v))>1)]
    if i==85:
        t=s(18,q[0])
        return [t%512,min(9,z(t))]
    k,b,h=q
    n={2:90,3:23}[k]
    d=1<<b
    answers=defaultdict(set)
    for x in range(n+d+1):
        answers[x%d].add(tuple(x+w<=n for w in range(h+1)))
    return [max(map(len,answers.values())),s(k,n)%d,s(k,n+2*d)%d,hit(k,n),hit(k,n+2*d)]


def inspect(i,rows):
    table=dict(rows)
    if i==9:
        survivors=[x for (m,x),a in rows if m==0 and a[1]>=12]
        assert all(x%256==1 for x in survivors) and len(survivors)==16
        assert table[0,385][1:]==[11,1,1]
        assert not any(a[3] and a[1]>=12 for (m,x),a in rows if m)
        allowed=lambda d:[x for (m,x),a in rows if m and a[1]>=d]
        assert min(allowed(24))==161793 and min(allowed(25))==1210369
        assert 1210369-161793==1<<20 and table[1,161793][3]==0
        return "Requiring one more zero moves the smallest eligible odd multiplier above 765,765. It jumps from 161,793 at 24 to 1,210,369 at 25. Keeping the divisor condition rules out all multipliers above one at just 12 zeros."
    if i==10:
        assert [(q[0],*a)for q,a in rows if a[0]>0]==[(693,65,1039,17,0)]
        return "One partner, 693, passes the arithmetic filter. It gives x = 65 and row 1,039. That count has 17 trailing zeros and needs at least 30."
    if i==81:
        assert all(a[1]==(n==2*k+1)for (k,n),a in rows if a[2])
        assert [q for q,a in rows if not a[2] and a[1]]==[(1,7)]
        return "Across all 32 allowances the original window returned just the halfway rows. One more step adds row 7 for one swap, and no additional hit at the other tested limits."
    if i==82:
        assert all(a[1]==(4 if a[3]else 1)and a[2]==(c%a[1]==0)for (k,c),a in rows)
        assert table[11,1][2]==1 and table[31,2][2]==0 and table[31,4][2]==1
        return "The halfway row itself demands both extra twos at 3, 7, 15, 31 and 63. Every other tested allowance already fits its ordinary LCM there."
    if i==83:
        assert all(u<=v<=f and (v==u)==(f==u)for (k,u),(_,v,count,p,f)in rows)
        assert [table[2,u][1]for u in [6,26,90]]==[26,90,90] and table[2,6][:4]==[5,26,352,0]
        return "All 108 starts landed no later than the first paying row. At two changes, 6 jumps to 26, then to 90. The first landing is a multiple of 32, yet it still is not a power of two."
    if i==84:
        assert table[3,7][:6]==[6,1,6,0,11,1]
        count=sum(a[-1]for q,a in rows)
        assert count>0
        return f"The first two zero counts hide a later change on {count} of these branches. The 7,15,23 branch reads 6,6,11. The power flags at 7 and 15 already disagree."
    if i==85:
        def support(p,d):return {n%p for (n,),a in rows if a[1]>=d}
        profile=[len(support(64,d))for d in range(10)]
        assert profile==[64,48,32,24,20,18,17,17,17,17]
        a=support(256,8)
        assert len(a)==18 and 101 in support(256,7)-a
        assert [(x,y)for x in a for y in a if x<y and x%64==y%64]==[(37,165)]
        return "Five zeros leave 18 six-bit endings. Six through nine leave 17. At eight zeros, 18 byte endings survive. Only 37 and 165 share six low bits."
    assert all(a[1]==a[2] and a[3:]==[1,0]for q,a in rows)
    assert table[2,5,32]==[3,0,0,1,0] and s(2,154)%64!=s(2,90)%64
    return "At five bits rows 90 and 154 agree. At six, 154 splits off and 218 still ties with 90. At phase modulus 32 and wait cap 32, three distinct messages suffice and are necessary given the last hit at 90."
