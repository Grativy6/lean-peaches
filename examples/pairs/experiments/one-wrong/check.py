"""Gen 1 #053 and #150. Exhaustive game search in Python and a constructive Rust comparison."""
from functools import cache
from itertools import combinations
from pathlib import Path
from math import comb
import json, re
from compare import run, stream, sha

ROOT=Path(__file__).resolve().parent

def tables():
    # The unbounded classification is proved in #053. Recover the finite inputs again by counting.
    rows=[]
    for k in range(2,10):
        for n in range(k+1,91):
            if sum(comb(n,i) for i in range(k+1)).bit_count()==1:
                rows.append((n,k))
    assert len(rows)==10
    terms=(ROOT/'origin/OtherFortyThree.terms').read_text()
    names=['Reference','Base','One','Five']
    ns=[int(re.search('@@ '+name+r' : Nat\nasN (\d+)',terms)[1]) for name in names]
    return [rows,[(x,x) for x,_ in rows],list(zip(ns,[1,0,0,1]))]

def fixed(pairs):
    # Each pair of different labels has to differ in d charged places.
    # Distribute repeated queries column by column. Keep the minimum and its multiplicity.
    needs=sorted({x^y for (x,a),(y,b) in combinations(pairs,2) if a!=b})
    needs=[x for x in needs if not any(y!=x and y&x==y for y in needs)]
    def next_digit(mask):
        return (mask&-mask).bit_length()-1
    @cache
    def choose(needed):
        if not needed:return 0,1
        if any(mask==0 for mask,_ in needed):return 10**6,0
        bit=1<<min(next_digit(mask) for mask,_ in needed)
        best,ways=10**6,0
        for k in range(1+max(t for mask,t in needed if mask&bit)):
            rest=[]
            for mask,t in needed:
                due=t-(k if mask&bit else 0)
                if due>0:rest.append((mask&~bit,due))
            price,n=choose(tuple(rest))
            if price+k<best:best,ways=price+k,n
            elif price+k==best:ways+=n
        return best,ways
    return lambda d:choose(tuple((x,d) for x in needs))

def adaptive(pairs):
    # Each nonnegative entry is the remaining wrong-reply budget for that possible source.
    # Treating identical question partitions as one leaves the minimax depth unchanged.
    bits=range(max(x.bit_length() for x,_ in pairs))
    questions=sorted({tuple((x>>j)&1 for x,_ in pairs) for j in bits})
    @cache
    def works(lives,blanks,left):
        active=[i for i,v in enumerate(lives) if v>=0]
        if len({pairs[i][1] for i in active})<=1:return True
        if left<=0:return False
        # A blank passes through unchanged. Its position may be chosen adversarially.
        if blanks and not works(lives,blanks-1,left-1):return False
        for a,b in combinations(active,2):
            if pairs[a][1]!=pairs[b][1] and lives[a]+lives[b]>=left:return False
        for column in questions:
            if len({column[i] for i in active})==1:continue
            for reply in (0,1):
                after=tuple(max(-1,v-(reply!=q)) for q,v in zip(column,lives))
                if not works(after,blanks,left-1):break
            else:return True
        return False
    def solve(t,e):
        start=(t,)*len(pairs)
        # Asking every useful digit 2t+e+1 times always suffices.
        for budget in range((2*t+e+1)*len(questions)+1):
            if works(start,e,budget):
                return budget
        raise AssertionError('Lost a solvable input')
    return solve

def build():
    for game,rows in enumerate(tables()):
        width=max(x.bit_length() for x,_ in rows)
        for j,(n,label) in enumerate(rows):
            for position in range(width):
                yield game,0,j,position,(n>>position)&1,label,0
        price=fixed(rows)
        solve=adaptive(rows)
        for t in range(4):
            for e in range(2):
                uses,plans=price(2*t+e+1)
                yield game,1,t,e,uses,plans,solve(t,e)
        for (a,(x,k)),(b,(y,m)) in combinations(enumerate(rows),2):
            if k!=m and (x^y).bit_count()==1:
                yield game,2,a,b,(x^y).bit_length()-1,0,0

def control(rows):
    for file,stamp in json.loads((ROOT/'origin/pins.json').read_text())['inside'].items():
        assert sha((ROOT/'origin'/file).read_bytes())==stamp,file
    assert stream(rows)==(ROOT/'results/rows.txt').read_bytes()
    prices=[r for r in rows if r[1]==1]
    assert len(prices)==24
    assert [r[-1] for r in prices if r[2:4]==(1,0)]==[8,8,5]
    assert [r[-2] for r in prices if r[2:4]==(1,0)]==[10,1,4495]
    assert (0,2,0,2,1,0,0) in rows
    assert (2,2,2,3,138,0,0) in rows
    # Two implementations can both be fooled by one permanently reversed physical position.
    assert 5^(1<<1)==7
    assert tables()[2][2][0]^(1<<138)==tables()[2][3][0]
    print('PASS all recorded rows. A stuck sensor can impersonate another input in both games.')
    for r in prices:
        print('price',*r)

spec=dict(run='Room A · #053 × #150 · One wrong reply',date='27 Dec 2026',
 question='Can we spend fewer readings by choosing the next bit after each reply?',
 scope='Ten warning winners, two questions. Four block starts, one question. Up to three unmarked errors and one visible blank. Repeats allowed.',
 python='Count the winning labels with Pascal sums. Solve the worst-case question game over surviving candidates. Distribute fixed readings by unmet distances.',
 rust='Construct the rows from the classification. Play an explicit strategy against every permitted reply history. Check disjoint witnesses and fixed plans.',
 shared='Both rely on the two earlier proofs for the input promises and the four success labels. Each fresh reading can spend one fault.',
 finding='One wrong reply costs 8 adaptive readings instead of 12 fixed on #053, and 5 instead of 6 on #150.',
 breakdown='24 price comparisons, all input bits and every one-position impersonation.',
 limits='Permanent sensor faults break the promise. The finite comparison does not reprove the original classifications.',
 receipt='python3 -B check.py · results/rows.txt · results/Comparison.txt')
if __name__=='__main__':run(__file__,spec,build,control,4)
