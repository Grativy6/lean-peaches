"""Construct optimal candidates. Exhaust exact covers at a fixed cost without using this search as a lower bound."""
from itertools import combinations,product
from collections import Counter
IDS='ABCDEFGH'
ORDER=[''.join(x) for x in product('01',repeat=7)
       if sum(a for a in range(1,8) if x[-a]=='1')==14]
FULL=[x+str(sum(int(x[-n]) for n in [3,5,6])%2) for x in ORDER]
def possibilities(s):return tuple(i for i,v in enumerate(FULL) if sum(a!=b for a,b in zip(s,v))<=2)
def view(s):return ''.join(IDS[i] for i in s)
def key(x,q):return ''.join(x[-int(a)] for a in q)
def ok(p,q):return len({key(ORDER[i],q) for i in p})==len(p)
def changed(x):return ''.join(str(1-int(c)) if i<2 else c for i,c in enumerate(x))
CELLS=sorted({p for s in product('01',repeat=8) if len(p:=possibilities(s))==3})
EXTRA=[possibilities(changed(x)) for x in FULL]
def subsets(q):
    legal=[(j,p) for j,p in enumerate(CELLS) if ok(p,q)]
    def visit(k,mask,v):
        if k<len(legal):
            yield from visit(k+1,mask,v)
            j,p=legal[k]
            alt=v.copy()
            for i in p:alt[i]+=1+int(EXTRA[i]==p)
            yield from visit(k+1,mask|(1<<j),alt)
        else:
            h=v[1]
            # All B through G need a common weight. A and H can each move one singleton.
            if h and all(x==h for x in v[2:7]) and h-v[0] in (0,1) and h-v[7] in (0,1):
                yield (mask|((h-v[0])<<32)|((h-v[7])<<33),q,h)
    yield from visit(0,0,[0]*8)

def run():
    rows=sorted([a for pair in combinations('1234567',2) for a in subsets(''.join(pair))],
                key=lambda t:(-t[2],t[1],t[0]))
    print('candidate columns',len(rows))
    def solve(left,used,slots):
        if left==0:return []
        if slots==0:return None
        live=[t for t in rows if t[0]&left==t[0] and t[1] not in used]
        if not live or max(t[0].bit_count() for t in live)*slots<left.bit_count():return None
        for entry in min(([t for t in live if t[0]>>i&1] for i in range(34) if left>>i&1),key=len):
            rest=solve(left^entry[0],used+[entry[1]],slots-1)
            if rest is not None:return [entry]+rest
    for size in range(1,7):
        sol=solve((1<<34)-1,[],size)
        if sol:
            print('one solution with',size,'double panels')
            for b,q,t in sorted(sol,key=lambda a:a[1]):
                print(q,t,' '.join(view(p) for i,p in enumerate(CELLS+[(0,),(7,)]) if b>>i&1))
            return
        print('no solution at',size,'in this restricted search')
    raise ValueError('no candidate')
if __name__=='__main__':run()
