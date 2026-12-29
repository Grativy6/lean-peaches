"""Finite menus, with distinct questions about what the recipient can distinguish."""
from functools import cache
from itertools import combinations,combinations_with_replacement
from math import comb,lcm,gcd,isqrt,factorial
from pathlib import Path
import json
data=json.loads(Path(__file__).with_name('menus-data.txt').read_bytes())
labels=[*range(17),32]


def cases(i):
    if i==90:return [(t,r) for t in range(1,13)for r in range(1,t+1)]
    if i==97:return [(m,)for m in range(65536)]
    if i==98:return list(combinations_with_replacement([q for q in range(1,143)if gcd(q,factorial(17))==1],3))
    if i==121:return [(x,*data['nodes']) for x in data['nodes']]
    if i==135:return [(x,)for x in range(84821,85112)]
    if i==143:
        plan=data['screens']
        m=1
        stages=[]
        for f,primes in [(lcm(*range(1,17)),plan['base']),*plan['stages']]:
            stages.append((m,f,*primes))
            m*=f
        return stages
    if i==145:return list(combinations([*range(18),32],2))
    raise ValueError(i)


@cache
def capacity(t,r):
    if not r or not t:return (1,0)
    value,neg=max(((j+1)*capacity(t-j,r-1)[0],-j) for j in range(1,t+1))
    return value,-neg


def subsets(n,k):
    return sum(comb(n,j)for j in range(k+1))


@cache
def pattern(n):
    return sum((subsets(n+j,14)%2)<<j for j in range(16))


@cache
def turn(q):
    return next(d for d in range(1,q+1) if pow(2,d,q)==1%q)


@cache
def conflict(a,b,n):
    return n%a<=17 and n%b<=17 and (n%a-n%b)%gcd(turn(a),turn(b))!=0


def screen(m,f,primes):
    live=[r+j*m for j in range(f)for r in ([0]if m==1 else labels)]
    answer=[m*f,len(live)]
    for p in primes:
        assert p>16 and all(p%a for a in range(2,isqrt(p)+1))
        image={subsets(n,16)%p for n in range(p)}
        d=turn(p)
        assert (m*f)%d==0
        residues={b for b in range(d)if pow(2,b,p)in image}
        live=[r for r in live if r%d in residues]
        answer.extend([d,len(residues),len(live)])
    return answer+live


def solve(i,q):
    if i==90:
        v,j=capacity(*q)
        return [v,j,int(v>=101)]
    if i==97:
        sig=[pattern(x)&q[0]for x in range(15,30)]
        x,y=next(((a+15,b+15)for a,b in combinations(range(15),2)if sig[a]==sig[b]),(-1,-1))
        return [len(set(sig)),x,y]
    if i==98:
        return [turn(p)for p in q]+[int(any(conflict(x,y,n)for x,y in combinations(q,2)))for n in data['clocks']]
    if i==121:
        x,*roster=q
        counts=[(d&-d).bit_length()-1 for y in roster if (d:=abs(x-y))]
        rent=sum(counts)
        width=max(counts)+1
        return [rent,width,max(0,rent+width-134),counts.count(width-1)]
    if i==135:
        x,=q
        if 42*abs(17*2972620476-7*x*x)>x*x:return [0,-1,-1,-1]
        slot,phase=divmod(x-84822,17)
        return [1,phase,slot,x-84822]
    if i==143:return screen(q[0],q[1],q[2:])
    a,b=(sum(1<<p for p in range(2,33)if n%p==0) for n in q)
    return [a,b,a^b,(a^b).bit_length()-1 if (a^b).bit_count()==1 else -1]


def route(n):
    tree=(2,(4,(8,(16,(32,(3,0,32),16),8),(3,12,4)),(3,6,(5,10,(7,14,2)))),
          (3,(9,9,(5,15,3)),(5,5,(7,7,(11,11,(13,13,1))))))
    trace=[]
    while isinstance(tree,tuple):
        d,yes,no=tree
        trace.append(d)
        tree=yes if n%d==0 else no
    return tree,trace


def inspect(i,rows):
    a=dict(rows)
    if i==90:
        assert a[7,6]==[96,1,0] and a[7,7]==[128,1,1]
        assert all(a[t,t-1][0]*4==3*a[t,t][0]for t in range(2,13))
        return "Seven draws in six rounds distinguish at most 96 thresholds. Seven rounds allow 128. At every tested budget of two or more, losing one round removes exactly a quarter of capacity."
    if i==97:
        good=[m for (m,),r in rows if r[0]==15]
        assert all(pattern(x)==pattern(x+16)for x in range(15,30)) and pattern(17)==pattern(33)
        assert min(map(int.bit_count,good))==10 and sum(m.bit_count()==10 for m in good)==106
        assert min(b for b in range(17)if a[(1<<b)-1,][0]==15)==14
        return "Exactly 106 ten-position panels separate the live starts and no smaller one does. Reading consecutively takes fourteen. Even the full panel leaves 17 tied with its late copy 33."
    if i==98:
        tests=data['clocks']
        def has(r,t):return all(r[3+tests.index(n)]for n in t)
        chosen=(19,37,67)
        key=[38,47,142]
        assert [q for q,r in rows if has(r,key)]==[chosen]
        assert all(a[chosen][3:]) and a[chosen][:3]==[18,36,66]
        for missing,panel in zip(key,[(19,41,67),(19,29,67),(19,23,37)]):
            assert has(a[panel],set(key)-{missing}) and not has(a[panel],[missing])
        return "Only clocks 19, 37 and 67 together reject 38, 47 and 142. They reject all 21 supplied rows. Omitting any one of the three challenge rows permits another trio."
    if i==121:
        by={q[0]:r for q,r in rows}
        assert len(by)==137 and sum(r[2]for r in by.values())==351
        assert [x for x,r in by.items()if r[2]==13]==[98,2146]
        assert sum(r[2]==0 for r in by.values())==32 and sum(r[1]for r in by.values())==997
        return "The individual requests total 351 bits. Only 98 and 2,146 need all thirteen bits. Thirty-two of the 137 addresses ask for no count bits."
    if i==135:
        assert a[84821,][0]==a[85111,][0]==0
        assert {(r[1],r[2])for q,r in rows if r[0]}==set((x,y)for x in range(17)for y in range(17))
        assert a[84966,][1:3]==[8,8]and a[84967,][1:3]==[9,8]
        return "Each of 17 plans uses 17 slots. Slot eight can mean 17 different starts. Sending the slot costs five bits with the plan. Naming one of all 289 starts costs nine."
    if i==143:
        period=1
        for q,r in rows:
            assert q[0]==period
            period*=q[1]
            assert r[2+3*(len(q)-2):]==labels
        assert period==lcm(*range(1,33))
        assert all(subsets(n,16)==1<<r for n,r in zip([*range(17),33],labels))
        return "Each stage leaves exactly 0 through 16 and 32. The final modulus is 144,403,552,893,600. Rows 0 through 16 and 33 realize them. Only 33 needs the warning."
    core=[(q,r)for q,r in rows if 17 not in q]
    required={r[-1]for q,r in core if r[-1]>=0}
    assert required=={2,3,4,5,7,8,9,11,13,16,32}
    assert all(any(r[2]>>d&1 for d in required)for q,r in core)
    assert all(route(n)[0]==n for n in labels) and max(len(route(n)[1])for n in labels)==6
    assert route(17)==route(1) and all(a[1,p][-1]==p for p in [2,3,5,7,11,13])
    return "Eleven questions are individually forced for a fixed menu and together separate the eighteen labels. The adaptive guide needs at most six. The route for 1 must ask six, and off-list 17 fools that route."
