"""Run the raw suffix monitors and compare successive partitions by behavior."""
from pathlib import Path
from itertools import combinations
from collections import deque,Counter
from math import comb,perm
import json
from compare import run,sha,stream

K=Path(__file__).resolve().parent
def state(seen,window,n,w):
    v=[0 if i in seen else w+1 for i in range(n)]
    for j,x in enumerate(window):v[x]=w+1-len(window)+j
    return sum(c*(w+2)**i for i,c in enumerate(v))

def graph(n,w,policy):
    # All IDs ever seen and the raw ordered suffix. Retain duplicates under
    # the turn clock. Merge two presentations only after comparing successors.
    empty=(frozenset(),())
    known={empty};pending=deque([empty]);moves={}
    while pending:
        seen,window=pending.popleft()
        code=state(seen,window,n,w)
        row=[]
        for x in range(n):
            if x in seen and x not in window:
                row.append(-1)
                continue
            recent=tuple(y for y in window if y!=x) if policy else window
            z=(seen|{x},(recent+(x,))[-w:])
            if z not in known:
                pending.append(z)
                known.add(z)
            row.append(state(*z,n,w))
        assert moves.setdefault(code,row)==row
    return moves

def refine(moves,w):
    # Each block is named by its smallest state code. A stop is a different
    # symbol from every live successor, including the least state.
    hs=sorted(moves)
    tables=[dict.fromkeys(hs,hs[0])]
    for _ in range(w+2):
        prev=tables[-1];reps={}
        table={}
        for q in hs:
            answers=tuple(-1 if v<0 else prev[v] for v in moves[q])
            table[q]=reps.setdefault(answers,q)
        tables.append(table)
    assert tables[-1]==tables[-2]
    return tables

def witness(a,b,moves,tables):
    depth=next((d for d,t in enumerate(tables)if t[a]!=t[b]),0)
    if not depth:return 0,0
    prefix=0
    for d in reversed(range(1,depth+1)):
        for i,(x,y)in enumerate(zip(moves[a],moves[b])):
            if tables[d-1].get(x,-1)==tables[d-1].get(y,-1):continue
            prefix=4*prefix+i
            if d==1:
                assert (x==-1)!=(y==-1)
                return depth,prefix
            assert x>=0 and y>=0
            a,b=x,y
            break
        else:raise AssertionError('Lost separating continuation')
    raise AssertionError('Bad depth')

def formula(n,w,d,policy):
    if not d or n<2 or (policy and n<=w):return 1
    if policy:
        if d==1:return sum(comb(n,j)for j in range(n-w+1))
        k=min(d,w+1)
        short=sum(comb(n,h)*perm(h,h+k-1-w) for h in range(w-k+2,w))
        return 1+short+comb(n,w)*(1+perm(w,k-1)*(2**(n-w)-1))
    if d<=w:
        return sum(comb(d-1,j)*perm(n,j)*(2**(n-j)-1)for j in range(min(n,d)))
    return 1+sum(perm(n,j)*comb(w-1,j-1)*2**(n-j)for j in range(1,min(n,w)+1))

def build():
    for policy in range(2):
        for n in range(7):
            for w in range(1,6):
                moves=graph(n,w,policy)
                tables=refine(moves,w)
                for d,t in enumerate(tables):
                    count=len(set(t.values()))
                    assert formula(n,w,d,policy)==count,(n,w,d,policy,count)
                    yield 0,policy,n,w,d,count
                for q,row in moves.items():
                    yield 1,policy,n,w,q,*row,*(t[q] for t in tables)
                if (n,w)==(4,2):
                    for a,b in combinations(sorted(moves),2):
                        yield 2,policy,n,a,b,*witness(a,b,moves,tables)
        # Wider alphabet. These are evaluations of counting formulas only.
        for w in range(1,6):
            for d in range(w+3):
                yield 3,policy,17,w,d,formula(17,w,d,policy)

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    types=Counter(r[0]for r in rows)
    assert types=={0:420,1:38074,2:4618,3:60}
    print('Records by type',sorted(types.items()))
    costs={(p,n,w,d):count for t,p,n,w,d,count in (r for r in rows if r[0] in (0,3))}
    assert [costs[p,4,2,2] for p in [0,1]]==[43,43]
    assert [costs[p,4,2,3] for p in [0,1]]==[81,47]
    assert costs[0,17,1,2]==1114113
    for p in [0,1]:
        transitions={r[4]:r[5:9]for r in rows if r[:4]==(1,p,4,2)}
        def reach(word):
            q=255
            for v in word:
                q=transitions[q][ord(v)-65]
                assert q!=-1
            return q
        witnessMap={(a,b):(depth,z)for t,model,n,a,b,depth,z in (r for r in rows if r[:2]==(2,p))}
        for word in ['AC','ABB']:
            a,b=sorted([reach('AB'),reach(word)])
            dep,z=witnessMap[a,b]if a!=b else (0,0)
            s=''.join('ABCD'[(z//4**j)%4]for j in reversed(range(dep)))
            print('Distinct IDs' if p else 'Turns','AB vs',word,'shortest',s or 'none')
            if word=='AC':assert dep==[3,2][p]
            else:assert dep==[1,0][p]
        assert max(d for d,x in witnessMap.values())==3
    for n in range(3,7):
        gap=costs[1,n,2,2]-costs[0,n,2,2]
        assert 2*gap==(n-4)*(n+1)*(2**(n-1)-1)
    print('PASS 70 raw graphs, every successor and class, 4-ID separating words')
    print('Formula evaluations at 17 IDs, width 1..5')
    for w in range(1,6):print(w,*(costs[p,17,w,w+1] for p in [0,1]))

spec=dict(run='Room A · #021 · Is this return late?',date='27–28 Dec 2026',
 question='If the only answer is late or allowed, what can we forget? Do the last two offers mean the last two distinct IDs?',
 scope='Exact, deterministic, no reset. Stop on first violation. Zero through six named IDs and positive widths through five. Seventeen-ID counts are separate formula evaluations.',
 python='Keep the raw suffix and the seen set. Explore each reachable state. Refine by future answers and find shortest distinguishing continuations by following the first split.',
 rust='Generate feasible timer vectors directly. Use the clock rules for successors and symbolic views for the depth partitions. Test candidate continuations in length and letter order.',
 shared='The same two recency rules, input alphabet, halt convention and one state-numbering format. Neither route measures time on a real clock.',
 finding='Four IDs, width two, two future offers. Both give 43 classes, but only the distinct-ID rule separates AB from AC that early. At full depth there are 81 versus 47.',
 breakdown='All 70 finite graphs, each successor and every partition through one step beyond stabilization. Shortest witnesses for every pair at four IDs and width two.',
 limits='Raw searches stop at six IDs. The 17-ID, width-one minimum is also proved in both languages. Other large counts use the counting argument.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
