"""Direct counts by subset size. Inputs are specified in warning.json."""
from math import comb,lcm
from functools import cache

@cache
def legal(n,k):
    return sum(comb(n,j) for j in range(k+1))


def widths(n,k):
    s=legal(n,k)
    return [(s-1).bit_length(),(s-1+(n>k)).bit_length()]


def hit(n,k):
    a,b=widths(n,k)
    return b-a


def zeros(n):
    if not n:return -1
    count=0
    while n%2==0:
        n//=2
        count+=1
    return count


@cache
def roster(k):
    c={11:332640,13:360360}[k]
    return [m-1 for m in range(2*k+2,c+1)if c%m==0]


def cases(i):
    if i==8:
        out=[]
        for d in range(1,18):
            w=1<<max(1,(d-1).bit_length())
            for t in range(1,d+1,2):
                for a in range(3):
                    x=t+a*w
                    out.extend((d,t,x,x+b*w)for b in range(1,4))
        return out
    if i==76:return [(n,)for n in range(256)]
    if i in [77,79]:return [(j,)for j in range(len(roster(i-66)))]
    if i==78:return [(k,2*k+b)for k in range(1,33)for b in range(3)]
    if i==80:return [(k,n)for k in [13,14]for n in range(256)]
    raise ValueError(i)


def solve(i,q):
    if i==8:
        d,t,x,y=q
        k=8*d+1
        guess=3+zeros(y-x)-zeros(d*comb(d-1,t-1))
        actual=zeros(y*legal(8*x-1,k)-x*legal(8*y-1,k))
        return [guess,actual]+[hit(n,k) for n in range(2*k,2*k+3)]
    if i==76:
        n,=q
        return [legal(n,10),*widths(n,10),hit(n,10),legal(n,10).bit_length()]
    if i in (77,79):
        k=i-66
        n=roster(k)[q[0]]
        s=legal(n,k)
        if k==11:return [n,332640//(n+1),s,*widths(n,k),hit(n,k)]
        delta=s-(1<<26)
        return [n,s,zeros(delta),int(delta%2048==0),int(delta%4096==0),hit(n,k)]
    k,n=q
    s=legal(n,k)
    if i==78:
        both=sum(comb(n,j)for j in range(n+1)if j<=k and n-j<=k)
        neither=sum(comb(n,j)for j in range(n+1)if j>k and n-j>k)
        return [s,both,neither,*widths(n,k)]
    c=lcm(*range(k,0,-2))
    return [c,s,c*s%(n+1),c*(s-1)%(n+1),*widths(n,k)]


def inspect(i,rows):
    z=dict(rows)
    if i==8:
        late={(d,t) for (d,t,x,y),r in rows if r[0]!=r[1]}
        assert late=={(17,1),(17,17)}
        assert z[17,1,1,33]==[8,10,0,1,0]
        assert all(r[2:]==[0,1,0]for q,r in rows)
        n=sum(r[0]!=r[1]for q,r in rows)
        return f"Only endings 1 and 17 at block 17 ran late ({n} pairs). The pair 1,33 gives ten zeros instead of eight. The warning still costs an extra bit at 275, with no increase on either neighboring row."
    if i==76:
        assert [n for (n,),r in rows if r[3]]==[21]
        assert z[10,]==[1024,10,10,0,11] and z[21,]==[1<<20,20,21,1,21]
        return "Only row 21 fills all 1,048,576 labels and has an illegal set left over. At row 10 the label space is also full, but no set can overflow."
    if i==77:
        assert [r[0]for q,r in rows if r[-1]]==[23]
        assert z[0,]==[23,13860,1<<22,22,23,1]
        assert any(r[0]==13859 and r[1]==24 and r[-1]==0 for q,r in rows)
        assert rows[-1][1][0]==332639
        return "One of 173 candidates pays. Dividing by 24 gives 13,860. Subtract one from each divisor to get rows 23 and 13,859. Only the first needs a 23rd bit."
    if i==78:
        assert all((r[1]==r[2]==0)==(n==2*k+1)for (k,n),r in rows)
        assert z[12,25]==[1<<24,0,0,24,25]
        assert z[12,24][1]==2704156 and z[12,26][2]==10400600
        return "At 24 runs, 2,704,156 starting subsets and their complements both fit. At 26, 10,400,600 starting subsets have neither side fit. At 25 every pair splits. Overflow needs bit 25."
    if i==79:
        assert [r[0]for q,r in rows if r[3]]==[27,5147]
        assert [r[0]for q,r in rows if r[4]]==[27]==[r[0]for q,r in rows if r[5]]
        assert max(r[2]for q,r in rows)==11
        return "Rows 27 and 5,147 are the only matches at eleven low bits. At twelve bits only 27 remains. It is the only paying row on this roster."
    assert all(r[2+(k==14)]==0 for (k,n),r in rows)
    assert z[14,30][2:4]==[3,0] and z[13,30][3]!=0
    assert [(k,n)for (k,n),r in rows if r[-2]!=r[-1]]==[(13,27),(14,29)]
    return "At 30 runs the odd allowance wants the empty set and the even one needs it removed. The only width increases were at 27 for thirteen swaps and 29 for fourteen."
