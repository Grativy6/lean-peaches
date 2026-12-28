"""Side A. Locate each edge by its midpoint and run whole classes of listeners together."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,permutations
import json,math
from compare import run,stream,sha
K=Path(__file__).resolve().parent
def index(n,x,y):
    assert x!=y
    return x*(n-1)+y-(y>x)

def paths(n):
    # Assign every unordered pair to a path and a position before
    # concatenating. Resolve the orientation by the parity of the position.
    k=n//2
    plans=[[-1]*(2*k) for _ in range(k)]
    for x,y in combinations(range(2*k),2):
        mid=(x+y+1)//2
        i=mid%k
        t=y-x-1 if mid<k else 2*k-y+x-1
        a,b=(x,y) if (t%2==1)==(mid<k) else (y,x)
        assert plans[i][t] in (-1,a) and plans[i][t+1]in (-1,b)
        plans[i][t:t+2]=a,b
    if n%2:
        last=[plans[0][1]]
        for i,p in enumerate(plans):
            assert last[-1]==p[1]
            last.append(p[0])
            plans[i]=p[1:]+[2*k,p[0]]
        plans.append(last)
    assert all(min(p)>=0 and len(set(p))==len(p)for p in plans)
    return plans

def braid(p):
    word=p[:1]
    for a,b in zip(p,p[1:]):word.extend([b,b,a,a,b])
    return word

def simulate(n,word,mask):
    # Oldest to newest. Ordinary list memory drops x on xyy exactly
    # when the corresponding bit of mask is one.
    kept=()
    answers=[]
    for z in word:
        answers.append(int(z not in kept))
        if kept and kept[-1]==z:
            if len(kept)==2 and (mask>>index(n,*kept))&1:kept=(z,)
        else:kept=(*kept[-1:],z)
    return answers

def inspect(n,word):
    # Independent unbounded history of all distinct IDs in recency order.
    # Stop at the first illegal return. Also record the directed switches read.
    order=[]
    tap=[]
    for j,z in enumerate(word):
        if z in order:
            if order.index(z)<len(order)-2:return j+1,tap
            if order[-1]!=z and j>=2 and word[j-2]==word[j-1]:tap.append((z,order[-1]))
            else:tap.append(None)
            order.remove(z)
        else:tap.append(None)
        order.append(z)
    return 0,tap

def masks(n):
    return [0,(1<<(n*(n-1)))-1,
      sum(1<<index(n,x,y)for x,y in permutations(range(n),2)if x<y),
      sum(1<<index(n,x,y)for x,y in permutations(range(n),2)if (31*x+17*y+3)%7<3)]

def stream_table(n):
    plan=paths(n)
    locations={}
    count=0
    for s,path in enumerate(plan,1):
        word=braid(path)
        error,tap=inspect(n,word)
        assert not error
        count+=len(word)
        answers=[simulate(n,word,m)for m in masks(n)]
        for pos,(z,pair) in enumerate(zip(word,tap,strict=True),1):
            u,v=pair if pair else (-1,-1)
            if pair:
                assert pair not in locations
                locations[pair]=s,pos
            truth=[a[pos-1]for a in answers]
            assert truth[0]==int(z not in word[:pos-1])
            assert (truth[0]!=truth[1])==bool(pair)
            yield 0,n,s,pos,0,z,u,v,*truth
    assert len(plan)==(n+1)//2 and count==5*math.comb(n,2)+len(plan)
    for x,y in permutations(range(n),2):
        yield 1,n,x,y,0,*locations[x,y]

def all_settings():
    # One Python integer stores a bit for each of the 2^20 possible tables.
    n=5
    total=1<<20
    all_masks=(1<<total)-1
    def stripe(j):
        if j<3:
            byte=sum(1<<i for i in range(8)if i>>j&1)
            return int.from_bytes(bytes([byte])*(total//8),'little')
        width=1<<(j-3)
        return int.from_bytes((bytes(width)+b'\xff'*width)*(total//(16*width)),'little')
    patterns=[stripe(i)for i in range(20)]
    recovered={}
    for s,path in enumerate(paths(n),1):
        word=braid(path)
        taps=inspect(n,word)[1]
        states={():all_masks}
        for step,z in enumerate(word,1):
            first=0
            next_states=defaultdict(int)
            for row,indices in states.items():
                if z not in row:first|=indices
                if len(row)==2 and z==row[-1]:
                    bit=patterns[index(n,*row)]
                    next_states[row]|=indices&~bit
                    next_states[(z,)]|=indices&bit
                elif row and row[-1]==z:next_states[row]|=indices
                else:next_states[(*row[-1:],z)]|=indices
            states={k:v for k,v in next_states.items()if v}
            assert sum(v.bit_count() for v in states.values())==total
            arc=taps[step-1]
            if arc:
                idx=index(n,*arc)
                assert first==patterns[idx]
                recovered[idx]=first
            else:
                idx=-1
                assert first in (0,all_masks)
            yield 2,n,s,step,0,idx,first.bit_count(),len(states)
    assert len(recovered)==20 and all(recovered[j]==patterns[j]for j in range(20))

def remove_one(n):
    # Only one episode changes. Find its lost measurements directly. Check
    # each missed switch by simulating the two policies on this new episode.
    plan=[braid(p)for p in paths(n)]
    for s,old in enumerate(plan):
        required=set(inspect(n,old)[1])-{None}
        for drop,z in enumerate(old):
            revised=old[:drop]+old[drop+1:]
            bad,read=inspect(n,revised)
            x=y=-1
            if not bad:
                missing=required-set(read)
                assert len(missing)==1
                x,y=missing.pop()
                assert simulate(n,revised,0)==simulate(n,revised,1<<index(n,x,y))
            if n==5 and not bad:
                all_words=plan.copy()
                all_words[s]=revised
                good=[simulate(n,w,0)for w in all_words]
                invisible=[i for i in range(20)if good==[simulate(n,w,1<<i)for w in all_words]]
                assert invisible==[index(n,x,y)]
            yield 3,n,s+1,drop+1,0,z,bad,x,y

def build():
    for n in range(2,31):yield from stream_table(n)
    yield from all_settings()
    for n in range(2,31):yield from remove_one(n)

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    for n in (5,17,30):
        lengths=Counter(r[2]for r in rows if r[:2]==(0,n))
        loc={(r[2],r[3]):(r[5],r[6])for r in rows if r[:2]==(1,n)}
        assert len(loc)==n*(n-1)==len(set(loc.values()))
        for t,p in enumerate(paths(n),1):
            word=braid(p)
            for step,probe in enumerate(inspect(n,word)[1],1):
                if probe:assert loc[probe]==(t,step)
        print('IDs',n,'episodes',len(lengths),'offers',sum(lengths.values()),'lengths',*lengths.values())
    assert sum(1 for r in rows if r[:2]==(0,17))==689
    for n in range(2,31):
        lost=Counter('illegal'if r[6]else 'one lost' for r in rows if r[:2]==(3,n))
        k=math.comb(n,2);s=(n+1)//2
        assert lost['illegal']==k-s and lost['one lost']==4*k+2*s
        if n in [5,17,30]:print('Deletion',n,dict(lost))
    print('PASS types',sorted(Counter(r[0]for r in rows).items()))
    print('PASS all 1048576 five-ID settings decoded, no resetting between edges in an episode')
    print('REJECT every single-offer deletion')

spec=dict(run='Room A · #021 · Nine episodes',date='28 Dec 2026',
 question='How many reset episodes and how many individual offers test every keep-or-forget choice?',
 scope='A fixed two-place policy. Each test starts empty and is legal by distinct IDs. The same policy survives resets. Every reply is visible. Test sizes 2 through 30, including 17.',
 python='Locate edges by midpoint, assemble paths and maintain a raw recency list. Simulate all five-name settings in parallel with one bit per possible table.',
 rust='Walk alternately around the circle, use a numbered listener and timers, then run each five-name table separately and reconstruct it from responses.',
 shared='Same family, label order, episode boundaries, response visibility and costs. One means first. The test is designed for members of a previously proved family.',
 finding='At 17 names nine episodes and 689 offers suffice together, and both are necessary. A single isolated test for each switch would use 272 episodes and 1088 offers.',
 breakdown='Per-offer outputs and switch addresses at 29 sizes. Every five-ID switch setting, and each of the 22714 possible single-offer deletions.',
 limits='The family describes every minimum two-turn listener from five IDs onward. Guarantees do not extend to arbitrary programs. The price excludes reset overhead.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
