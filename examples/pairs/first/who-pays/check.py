"""Independent exact-integer control for card 121. Standard library only."""
from pathlib import Path
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb, prod, factorial
import re

here = Path(__file__).resolve().parent
lean = (here/'lean/pinned/ShortTable.lean').read_text()
rocq = (here/'rocq/pinned/FullAddresses.v').read_text()
def numbers(s):
    return list(map(int,re.findall(r'\d+',s)))
xs = numbers(lean.split('def short137 : Finset ℕ :=')[1].split('].toFinset')[0])
assert xs == numbers(rocq.split('Definition addresses:list Z :=')[1].split('].')[0])
assert len(xs)==len(set(xs))==137


def depth(x):
    assert x
    return (x & -x).bit_length()-1


def true_count(n,k=137):
    return sum(comb(n,i) for i in range(k+1))


def profile(points):
    result={}
    for x in points:
        v=[depth(x-y) for y in points if y!=x]
        width=1+max(v)
        cost=sum(v)+width-134
        assert sum(v)>=127 and width>=7 and cost>=0
        assert true_count(x)%(2**cost)==0
        result[x]=(sum(v),width,cost)
    return result


def labels(columns,mask):
    bills={}
    for x,(_,_,price) in columns.items():
        bills[x & mask]=max(bills.get(x & mask,0),price)
    return sum(bills[x & mask] for x in columns)


def quote(values):
    return [labels(values,2**d-1) for d in range(8)]


def dropped(values):
    # Correct by 2^(width-1) times the product with i omitted,
    # at input n+A. The denominator 2^134 is canceled exactly.
    for i,(rent,width,rate) in values.items():
        if rate==0:
            continue
        u=width-1
        bills=[147-u-values[x][0]+depth(x-i) for x in xs if x!=i]
        level=max(12,max(bills))
        assert level<=19
        def delta(n):
            value=2**u*prod(n+(1<<level)-x for x in xs if x!=i)
            q,r=divmod(value,1<<134)
            assert r==0
            return q
        assert depth(delta(i))==rate-1
        assert all(depth(delta(j))>=13 for j in xs if i!=j)
        for t in range(6):
            n=i+t*(1<<width)
            assert depth(true_count(n)+delta(n))==rate-1
        if i in (98,2146):
            assert level==12 and rate==13 and delta(i)%8192==4096
            print('Witness',i,'shift',1<<level,'genuine and rival remainders modulo 8192',
                  true_count(i)%8192,(true_count(i)+delta(i))%8192)
    print('PASS all 105 paid addresses. At every other address all 13 digits agree.')


def alternative_questions(values):
    @cache
    def best(mask,word,d):
        side=[i for i in xs if i & mask==word]
        total=len(side)*max(values[i][2] for i in side)
        if d:
            for j in range(7):
                if mask>>j & 1:
                    continue
                new=mask | 1<<j
                total=min(total,best(new,word,d-1)+best(new,word|1<<j,d-1))
        return total
    picked=[]
    adaptive=[]
    for d in range(8):
        costs=[(labels(values,sum(1<<j for j in p)),p) for p in combinations(range(7),d)]
        amount,key=min(costs)
        assert sum(t==amount for t,_ in costs)==1
        picked.append(amount)
        adaptive.append(best(0,0,d))
        print('Questions',d,'best fixed',amount,'at',tuple(j+1 for j in key),
              'best adaptive',adaptive[-1])
    assert picked==[1781,1446,1156,920,700,483,389,351]
    assert adaptive==[1781,1446,1023,793,582,446,383,351]


if __name__=='__main__':
    assert depth(factorial(137))==134
    values=profile(xs)
    assert sum(2**(r-127) for r,w,c in values.values())==2816
    assert sum(w for r,w,c in values.values())==997
    assert sum(c for r,w,c in values.values())==351
    freq=Counter(c for r,w,c in values.values())
    print('Charges',sorted(freq.items()))
    assert freq[0]==32 and [i for i in xs if values[i][2]==13]==[98,2146]
    assert {i%128 for i in xs if values[i][2]==0}=={j for j in range(128) if true_count(j,9)%2}
    assert {i%128 for i in xs}==set(range(128))
    assert quote(values)==[1781,1574,1438,1149,707,483,389,351]
    print('Prefix prices',quote(values))
    # Move every center by a different multiple of its own cell width.
    for shift in [1,4,57]:
        other={i:i+(shift+i)*2**values[i][1] for i in xs}
        table=profile(list(other.values()))
        assert all(values[i]==table[other[i]] for i in xs)
        assert all(depth(other[i]-other[j])==depth(i-j) for i,j in combinations(xs,2))
        assert quote(table)==quote(values)
    dropped(values)
    alternative_questions(values)
    print('PASS 137 addresses, three relocated lists, all 128 fixed panels and the adaptive search.')
