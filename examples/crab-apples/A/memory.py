"""Position sets for binary readers. The least period determines future identity."""
from math import comb
from functools import cache
from itertools import product


def cases(i):
    if i==92:return [(b,y)for b in range(1,11) for y in range(1<<b)]
    if i in (94,95):return [(n,)for n in range(2048)]
    if i==96:return [(d,)for d in range(1,41)]
    if i==124:return [(d,)for d in range(14)]
    if i==125:return list(product(range(3),repeat=3))
    raise ValueError(i)


@cache
def ways(n,k):
    return sum(comb(n,j) for j in range(k+1))


def price(n):
    return (n-1).bit_length()if n else -1


@cache
def word(k,b):
    width=1<<b
    a=[ways(n,k)%width for n in range(width<<(k.bit_length()-1))]
    while len(a)>1 and a[:len(a)//2]==a[len(a)//2:]:a=a[:len(a)//2]
    groups=[[]for _ in range(width)]
    for n,y in enumerate(a):groups[y].append(n)
    return a,groups


@cache
def cubic():
    # z=1+4t. Critical condition 3z²+5=8(6t²+3t+1).
    t=0
    for h in (1,2,4,8,16,32,40):
        m=1<<h
        t=(t-(6*t*t+3*t+1)*pow(12*t+3,-1,m))%m
        assert (6*t*t+3*t+1)%m==0
    z=1+4*t
    value=lambda n:1+(n*n*n+5*n)//6
    series=[value(z),value(-z),378]
    ans=[[]for _ in range(41)]
    for y in series:
        matches=[0,1]
        for b in range(1,41):
            m=1<<b;target=y%m
            matches=[n for r in matches for n in (r,r+m) if value(n)%m==target]
            ans[b].extend([target,len(matches),price(len(matches))])
    return ans


@cache
def zero(k):
    current=list(range(1<<(k.bit_length()-1)))
    answer=[len(current)]
    for b in range(1,15):
        step=1<<(k.bit_length()+b-2)
        current=[n for x in current for n in (x,x+step) if ways(n,k)%(1<<b)==0]
        answer.append(len(current))
    return answer


def solve(i,q):
    if i==92:
        b,y=q
        a,groups=word(16,b)
        pos=groups[y]
        return [len(a),price(len(a)),price(len(pos)),len(pos),*pos]
    if i==94:
        n,=q
        a,_=word(7,9)
        result=[a[n],a[(n+1)%2048]]
        if a[n]:return result+[-1,-1]
        step=2048
        while step>1 and not any(a[n%(step//2)::step//2]):step//=2
        return result+[step.bit_length()-1,n%step]
    if i==95:
        y,=q
        return [x for b,t in [(11,y),(12,y),(12,y+2048)]
                for count in [len(word(14,b)[1][t])]for x in (count,price(count))]
    if i==96:return cubic()[q[0]]
    if i==124:
        b,=q
        a=zero(46)
        return [a[b],a[b+1],2*a[b]-a[b+1],int(b%4 in (1,2))]
    answer=[];flags=[]
    for k in (11,14,46):
        known={}
        c=zero(k);ambiguous=False
        for d,label in enumerate(q,9):
            answer.extend([c[d],c[d+1]])
            if known.setdefault((c[d],label),c[d+1])!=c[d+1]:ambiguous=True
        flags.append(int(ambiguous))
    return answer+flags


def inspect(i,rows):
    a=dict(rows)
    if i==92:
        assert all(r[:4]==[16<<b,b+4,4,16]for (b,y),r in rows)
        for b in range(1,11):
            assert sorted(n for y in range(1<<b)for n in a[b,y][4:])==list(range(16<<b))
        return "At each of ten widths every reading recurs at 16 positions in the shortest period. The reading leaves four bits to remember. Without it the price is b+4."
    if i==94:
        endings={(r[2],r[3])for q,r in rows if r[0]==0}
        assert endings=={(4,15),(6,23),(10,134),(10,410),(10,453),(11,836)}
        assert sum(r[0]==0 for q,r in rows)==167 and a[15,][1]==221 and a[31,][1]==57
        assert len(word(7,9)[0])==2048
        return "The zero set splits into six maximal suffix classes containing 128, 32, 2, 2, 2 and 1 positions. Describing a class takes three bits. Naming any of the 167 futures takes eight."
    if i==95:
        assert all(2*r[0]==r[2]+r[4] for _,r in rows)
        assert a[0,]==[124,7,60,6,188,8]
        return "From eleven zeros, the next zero cuts the cost from seven to six bits. A one raises it to eight. The new period has twice as many positions, with 60 + 188 = 2 × 124."
    if i==96:
        assert a[2,][0]==2 and a[2,][3]==0
        assert a[15,][:3]==a[15,][-3:]==[378,257,9] and a[18,][2::6]==[10,11]
        assert a[40,][:3]==[60692726138,1048577,21] and a[40,][-3:]==[378,1025,11]
        assert all(r[2]==r[5]==(b+1)//2+1 for (b,),r in rows)
        return "Both paths start at 378 with 257 futures at fifteen bits. At forty bits the critical reading has 1,048,577 futures and the fixed number still has 1,025. Both critical streams follow the same bit price here."
    if i==124:
        assert a[9,][:2]==[968,1096] and a[11,][:2]==[968,1224]
        for b in range(14):
            for c in range(b):
                if (a[b,][0],a[b,][3])==(a[c,][0],a[c,][3]):assert a[b,][1]==a[c,][1]
        return "Nine and eleven have the same parity and both give 968. The next totals are 1,096 and 1,224. The low-bit XOR distinguishes every conflicting next count here."
    assert all(r[-3:]==[int(q[0]==q[1]),int(q[1]==q[2]),int(q[0]==q[2])]for q,r in rows)
    assert [q for q,r in rows if not any(r[-3:])]==[q for q,r in rows if len(set(q))==3]
    return "Each of the three limits forces a different pair of depths apart. The six permutations of three distinct labels work on this triangle. Every assignment using fewer than three fails."
