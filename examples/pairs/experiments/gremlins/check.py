"""A token reader, complete count sets, and direct searches for shortest conflicts."""
from collections import Counter
from itertools import product
from compare import run,stream
KEY='gremlin'

def counts(t,w):
    # Between dividers the state is the matched prefix length, or -1
    # for a dead token. Bit k means exactly k complete occurrences.
    transitions={}
    for q in range(-1,len(w)+1):
        transitions[q]={(-1,0),(0,int(q==len(w)))}
        if 0<=q<len(w):transitions[q].add((q+1,0))
    states={0:1}
    for c in t+'.':
        nxt={}
        for q,mask in states.items():
            if c=='?':moves=transitions[q]
            elif c=='.':moves=[(0,int(q==len(w)))]
            else:moves=[(q+1 if 0<=q<len(w) and c==w[q] else -1,0)]
            for dest,delta in moves:
                nxt[dest]=nxt.get(dest,0)|(mask<<delta)
        states=nxt
    return states[0]

def price(mask):
    return (mask&-mask).bit_length()-1,mask.bit_length()-1,mask

def chain(n,choices,blurred):
    join='?' if blurred else 'x'
    return KEY+''.join((join if choices>>i&1 else '.')+KEY for i in range(n-1))

def conflicts(n):
    # Actual words, then enumerate every subfamily of the active
    # positions. This job quotes only the n printed starts.
    remaining=[]
    for active in range(1<<(n-1)):
        t=chain(n,active,False)
        remaining.append(sum(token==KEY for token in t.split('.')))
    for active,w in enumerate(remaining):
        candidates=[]
        if w==0:
            choice=active
            while choice:
                if remaining[choice]==0:candidates.append(choice.bit_count())
                choice=(choice-1)&active
        least=min(candidates,default=-1)
        yield 3,n,0,active,0,w,least,candidates.count(least)

def scalar_blocks():
    # One fixed Unicode scalar at a time. A literal ? is punctuation here.
    for start in range(0,0x110000,1024):
        if 0xd800<=start<0xe000:continue
        count=moment=middle=0
        for i in range(start,start+1024):
            c=chr(i)
            word=(c.isascii() and c.isalnum()) or c=='_'
            if not word:
                count+=1
                moment+=i
            middle+=int('gre'+c+'lin'==KEY)
        yield 4,start,0,0,0,count,moment,middle

def build():
    for idx,w in enumerate(['a','aa','ab']):
        for n in range(9):
            for code,row in enumerate(product('ab.?',repeat=n)):
                yield 0,n,idx,code,0,*price(counts(''.join(row),w))
    seed=KEY+'.'+KEY
    for code in range(1<<15):
        t=''.join('?' if code>>i&1 else c for i,c in enumerate(seed))
        yield 1,15,0,code,0,*price(counts(t,KEY))
    for n in range(2,14):
        for code in range(1<<(n-1)):
            yield 2,n,0,code,0,*price(counts(chain(n,code,True),KEY))
        yield from conflicts(n)
    yield from scalar_blocks()
    # Periodic, overlapping and displaced starts. Each seed symbol has
    # three states, intact, blurred, or replaced with a divider.
    for idx,(w,seed) in enumerate([('aaa','aaaaaaa'),('aba','abababa'),(KEY,KEY)]):
        for code,run in enumerate(product(range(3),repeat=len(seed))):
            unit=''.join([c,'?','.'][d]for c,d in zip(seed,run))
            for turn,t in enumerate([unit+'?'+unit,unit+'?'+w+'?'+unit+'?'+w]):
                yield 5,len(t),idx,code,turn,*price(counts(t,w))

def control(rows):
    groups=Counter(x[0]for x in rows)
    assert groups=={0:262143,1:32768,2:8190,3:8190,4:1086,5:13122}
    holes=Counter()
    for kind,n,idx,code,turn,lo,hi,menu in rows:
        if kind not in [0,1,2,5]:continue
        actual=[i for i in range(lo,hi+1) if menu>>i&1]
        if len(actual)==1:holes['fixed']+=1
        elif len(actual)==hi-lo+1:holes['interval']+=1
        elif actual==list(range(lo,hi+1,2)):holes['parity']+=1
        else:
            assert actual==[*range(lo,hi-1),hi]
            holes['one gap']+=1
    print('PASS',sorted(groups.items()),sorted(holes.items()))
    only=[r[3]for r in rows if r[0]==1 and r[5:] == (0,2,5)]
    assert only==[1<<7]
    print('PASS unique parity gap on the 15-cell page at one-based position 8')
    for t,expected in [('gremlin?gremlin',5),('gremlin?gremlin?gremlin',11),
          ('gremlin?gremlin.gremlin?gremlin',21),('gremlin?gremlin.?remlin',15)]:
        mask=counts(t,KEY)
        assert mask==expected
        print('PASS',t,[j for j in range(mask.bit_length()) if mask>>j&1])
    assert sum(r[5]for r in rows if r[0]==4)==1112064-63
    assert sum(r[7]for r in rows if r[0]==4)==1
    print('PASS 1112064 Unicode scalars. 63 word characters. Exactly one lowercase m.')
    for n in range(2,14):
        costs={r[6] for r in rows if r[:2]==(3,n) and r[6]>=0}
        assert costs==set(range((n+1)//2,2*n//3+1))
        if n in [3,4,6,13]:print('Linked joins',n,'starts, shortest negative sizes',sorted(costs))
    assert counts(KEY+'?'+KEY,KEY)!=7
    print('REJECT interval fill. Optional words may share a single slot.')

spec=dict(run='Room A · #019 × #023 ↔ #200 · How many gremlins?',date='28 Dec 2026',
 question='Which exact whole-word counts can appear when every blurred character can change independently?',
 scope='Exact case. ASCII word characters. All masks of a 15-cell page, short pages up to eight cells, chains of 2 to 13 words and overlapping periodic examples. One separate scalar audit.',
 python='Read tokens from left to right with a state for an unfinished word and a bit for every count. Price a negative explanation by testing all subsets of broken joins.',
 rust='Pack compatible windows starting on the right. Count the uses of each hidden position. Compute minimum explanations and their multiplicities by extending a path.',
 shared='Same word rule, one character per blank, no link between replacements. Only the designated starts count as quotes in the separate conflict exercise.',
 finding='At three copies with both joins blurred, 0, 1 and 3 matches are possible. Two is impossible. Giving the third word a private blurred letter instead restores all four counts.',
 breakdown='All exact count sets, not just their extremes. Conflict sizes and multiplicities for 8190 completed chains. All Unicode scalar values grouped by 1024 consecutive code numbers.',
 limits='A literal substring search, a shared correction across blanks or length-changing edits may give different answers. The conflict comparison uses linked rows, unlike unrestricted quote menus.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
