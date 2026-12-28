"""Clear-leaf partitions with fixed roles. Exact covers first, then minimize the worst depth."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product,permutations
from pathlib import Path
import json
here=Path(__file__).resolve().parent
old=here.parent/'three-explanations'
axes=range(8)
clear=frozenset((i,j)for i,j in product(axes,repeat=2) if not i&j)
complements=frozenset((i,7-i)for i in axes)
members={k:frozenset(i for i in axes if k>>i&1) for k in range(1,256)}
masks={v:k for k,v in members.items()}
def need(ok,detail):
    if not ok:raise ValueError(detail)
def mask(t):
    a=frozenset(i for i,j in t);b=frozenset(j for i,j in t)
    need(frozenset(product(a,b))==t,'not a product')
    return masks[a],masks[b]
def code(tile):return '%02x%02x'%mask(tile)
def ways():
    # Build all admissible blocks independently of any complement.
    possible=[frozenset(product(a,b))for a,b in product(members.values(),repeat=2)
              if len(a)*len(b)>=3 and all(not i&j for i,j in product(a,b))]
    need(len(possible)==len(set(possible))==528,'rectangle count')
    def visit(cells,used,allowed):
        if not cells:
            yield tuple(sorted(used,key=code));return
        options=defaultdict(list)
        for tile in allowed:
            for p in tile:options[p].append(tile)
        pivot=min(cells,key=lambda p:(len(options[p]),p))
        for tile in options[pivot]:
            yield from visit(cells-tile,used+[tile],[other for other in allowed if other.isdisjoint(tile)])
    result=list(visit(clear,[],possible))
    need(len(result)==len(set(result)),'repeated partition')
    return sorted(result,key=lambda t:tuple(map(code,t)))

def scan(tiles):
    @lru_cache(None)
    def cuts(a,b):
        active=tuple(t for t in tiles if any(i in a and j in b for i,j in t))
        out=[]
        for who,values in enumerate([a,b]):
            for x in members.values():
                if not x<values or masks[x]>masks[values-x]:continue
                if any(len({p[who] in x for p in tile})!=1 for tile in active):continue
                left,right=((x,b),(a-x,b)) if who==0 else ((a,x),(a,b-x))
                out.append(('AB'[who],masks[x],left,right))
        return out
    @lru_cache(None)
    def solve(a,b):
        cells=frozenset(product(a,b))
        if not cells&clear:return 0,False
        if cells in tiles:return 0,True
        best,tree=99,None
        for who,tag,left,right in cuts(a,b):
            d,l=solve(*left)
            if d+1>=best:continue
            e,r=solve(*right)
            if max(d,e)+1<best:best,tree=max(d,e)+1,[who,tag,l,r]
        return best,tree
    @lru_cache(None)
    def pressure(a,b,d):
        # Allow a constant bit or early stop in addition to every proper cut.
        count=len(complements&set(product(a,b)))
        if d==0:return count
        least=pressure(a,b,d-1)
        for who,tag,left,right in cuts(a,b):
            least=min(least,max(pressure(*left,d-1),pressure(*right,d-1)))
        return least
    top=(members[255],members[255])
    best,tree=solve(*top)
    forced=pressure(*top,2)
    first=['%s%02x'%(who,m) for who,m,_,_ in cuts(*top)]
    return best,tree,forced,first

def play(tree,i,j):
    word=''
    while type(tree)==list:
        who,m,l,r=tree
        need(who in ('A','B') and 1<=m<255,'bad speaker or mask')
        yes=bool(m>>(i if who=='A'else j)&1)
        word+=('0'if yes else'1')
        tree=l if yes else r
    need(type(tree)is bool,'missing leaf')
    return word,tree

def check_tree(tree):
    groups=defaultdict(set); depths=[]; answers={}
    for a,b in product(axes,repeat=2):
        path,yes=play(tree,a,b)
        need(yes==(a&b==0),(a,b))
        need(answers.setdefault(path,yes)==yes,'mixed verdict')
        depths.append(len(path))
        if yes:groups[path].add((a,b))
    for word in answers:need(all(word[:j]not in answers for j in range(len(word))),'not prefix-free')
    need(len(groups)==8 and min(map(len,groups.values()))>=3,'floor')
    return max(depths),sorted(code(x)for x in groups.values())

def records():
    table=[]
    for tiles in ways():
        need(len(tiles)==8 and all(len(t&complements)==1 for t in tiles),'complement cover')
        best,tree,peak,openings=scan(tiles)
        parts=list(map(code,tiles))
        if tree is not None:need(check_tree(tree)==(best,parts),'tree/cover mismatch')
        need(peak>4,'two-step bound')
        table.append(dict(groups=parts,depth=best if tree else None,pressure=peak,openings=openings,tree=tree))
    numbers={tuple(x['groups']):i for i,x in enumerate(table,1)}
    for row in table:
        orbit=set()
        for perm in permutations(range(3)):
            def move(x):
                return sum(((x>>old)&1)<<new for new,old in enumerate(perm))
            for swap in (False,True):
                tags=[]
                for t in row['groups']:
                    left,right=[frozenset(move(x)for x in members[int(s,16)]) for s in (t[:2],t[2:])]
                    tags.append(code(frozenset(product(right,left)if swap else product(left,right))))
                orbit.add(numbers[tuple(sorted(tags))])
        need(all(table[i-1]['depth']==row['depth']for i in orbit),'depth changed on symmetry')
        row['family']=min(orbit)
    return table

def serialize(rows):
    def line(row):return ' '.join([*row['groups'],str(row['depth']or 99),str(row['pressure']),str(row['family']),','.join(row['openings'])or '-'])
    return ''.join(line(t)+'\n'for t in rows).encode('ascii')

def audit(rows):
    cost=Counter((x['depth'],x['pressure'])for x in rows)
    moves=Counter(i for x in rows for i in x['openings'])
    need(cost=={(None,8):34,(6,5):18,(7,6):12},cost)
    need(moves=={f'{s}{t:02x}':5 for s in 'AB' for t in (2,4,16)},moves)
    need(all(len(x['openings'])==int(x['depth']is not None) for x in rows),'openings')
    tree=json.loads((old/'common/tree.json').read_text())
    depth,key=check_tree(tree)
    i=next(j for j,x in enumerate(rows) if x['groups']==key)
    need(rows[i]['depth']==depth==6,'old witness')
    print('Original tree corresponds to partition',i+1)
    print('Distinct covers',len(rows),'cost and pressure',dict(cost))
    print('Number by first unlabelled cut',dict(moves))
    fam=Counter(r['family']for r in rows)
    need(fam=={1:12,3:6,4:12,5:12,8:6,9:12,32:4},fam)
    print('Families by first member and size',dict(fam))
    print('DIGEST',sha256(serialize(rows)).hexdigest())
    return i
if __name__=='__main__':audit(records())
