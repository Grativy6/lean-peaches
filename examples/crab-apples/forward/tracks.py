"""Count by moving through explicit rows. See tracks.json for the finite scope."""
from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache
from collections import Counter

def schedules():
    # examples/ladder/README.md, "When a blank and a mistake arrive together".
    quartets=[(1,16,49,64),(1,16,49,33),(64,49,16,32)]
    posts=[j for a in (2,18,34,50)for j in range(a,a+14)]
    eights=[(1,64,16,16,49,49,32 if j<32 else 33,j)for j in posts]
    bands=[]
    for n in (0,1,2):
        group=[tuple(sorted(sum(q+e,()))) for q in combinations_with_replacement(quartets,4-2*n)
               for e in combinations_with_replacement(eights,n)]
        bands.append(group)
    x=(16,16,16,48,49,49,49,49,1,1,64,64,32,33,31,50)
    bands.append([tuple(sorted(x)),tuple(sorted(65-j for j in x))])
    assert list(map(len,bands))==[15,336,1596,2]
    return sum(bands,[])

def cases(i):
    if i==54:return [(d,)for d in [*range(128),255,511,1023,4096]]
    if i==59:
        start=tuple((32-2*j)%17 for j in range(16))
        def swap(a,b):
            v=list(start);v[a],v[b]=v[b],v[a];return tuple(v)
        return [start,start[::-1],*(swap(a,b)for a,b in combinations(range(16),2))]
    if i==60:return list(product(range(8),range(3),range(3),range(3)))
    if i==62:return [(m,d)for m in range(2,21) for d in range(1,4*m+1)]
    if i==63:return schedules()
    if i==67:return [(1<<k,)for k in range(1,13)]
    if i==68:return list(combinations(range(17),2))
    raise ValueError(i)

def raw(m):
    for a in (1,m,2*m):
        yield [j for j in range(4*m+2) if j!=a and j!=4*m+1-a]

@lru_cache(None)
def losses(m,d):
    return [[sum(1<<j for j in row[:z]+row[z+d:])for z in range(len(row)-d+1)] for row in raw(m)]

def starts(d,ending):
    rail=[int(j in (1,14,16))for j in range(17)]
    rest=[0]+[1]*(d+1)+ending
    keys=0
    for i in range(7):
        if rail[i]:continue
        seen={i}
        for b in rest:
            seen={k for x in seen for k in range(x,min(17,x+7))if rail[k]==b}
            if not seen:break
        if seen:keys|=1<<i
    return keys

def address(a,b):
    labels=list(range(1,17))+(list(range(17))*2+list(range(1,16)))*8+[0]
    assert len(labels)==409
    def walk(turns,fixed):
        pos=0;visits=[set()for _ in range(17)];edges=[]
        for t,target in enumerate(turns+[None]):
            start=pos
            cells={labels[start]:start}
            if fixed:
                pos=(16+49*(t//2)+17*(t%2)+target if t<16 else 408)
                for z in range(start,pos+1):cells[labels[z]]=z
            else:
                while len(cells)!=17 or (target is not None and labels[pos]!=target):
                    pos+=1
                    if pos==len(labels):return [-1]*17
                    cells[labels[pos]]=pos
            if t:cells[labels[start]]=start
            assert len(cells)==17 and max(cells.values())==pos
            if t>0:assert min(cells.values())==start
            if t<16:assert labels[pos]==target
            for label,z in cells.items():visits[label].add(z)
            edges.append(pos)
        assert [len(v)for v in visits]==[9 if j in (a,b) else 17 for j in range(17)]
        return edges
    return walk([a,b]*8,True)+walk([a,b]*8,False)+walk([b,a]*8,False)

def solve(i,c):
    if i==54:return [starts(c[0],[0,0,1,0,1]),starts(c[0],[0,1,1,1,1])]
    if i==59:
        here=0
        for target in c:
            here+=16
            while here%17!=target:here+=1
        return [here+17,(here+16).bit_length()]
    if i==60:
        suppliers,early,late,gone=c
        open_hubs=set(range(3))-{early,gone}
        exits={j for j in open_hubs if j!=late}
        direct=any(suppliers>>j&1 for j in range(3) if j!=late)
        return [sum(1<<j for j in exits),int(direct or bool(exits))]
    if i==62:
        m,d=c
        mask=sum(1<<j for j in (1,m,3*m+1))
        common=(1<<(4*m+2))-1
        for a,b in combinations(losses(m,d),2):
            for u in a:
                for v in b:
                    if (u^v)&mask==0:common&=u^v
        return [common.bit_count(),*[j for j in range(4*m+2)if common>>j&1]]
    if i==63:
        parts=[[sum(((mask>>j)&1)<<t for t,j in enumerate(c))for mask in side]for side in losses(16,17)]
        counts=[0]*17;drop=16
        for x,y in combinations(parts,2):
            for a in x:
                for b in y:
                    diff=a^b
                    counts[diff.bit_count()]+=1
                    drop=min(drop,(diff>>1).bit_count())
        assert sum(counts)==6912
        least=next(j for j,z in enumerate(counts)if z)
        return [least,counts[least],drop]
    if i==67:
        answer=[]
        for row in raw(c[0]):
            for q,w in [(3,[0,1,0,-1,0,-1,0,0,0,0]),(20,[0,0,1,1,7,7,3,3,9,9])]:
                weights=[w[x%10]for x in row]
                total=sum(weights)
                if q==3:answer.append(total%q)
                answer.append(sum(1<<score for score in {(total-v)%q for v in [0,*weights]}))
        return answer
    if i==68:return address(*c)
    raise ValueError(i)

def inspect(i,rows):
    d=dict(rows)
    if i==54:
        assert all(a and b and a&b==0 and a<4 and b%4==0 for a,b in d.values())
        return "Even with 4,096 positions of preview the two equal-length requests require disjoint first moves."
    if i==59:
        assert rows[0][1]==[529,10]and rows[1][1]==[321,9]
        assert next(v for q,v in rows if q[0]==16)==[495,9]
        assert [x for x,v in rows[2:] if v[1]>9]==[rows[-1][0]] and rows[-1][1]==[514,10]
        return "119 of the 120 swaps fit in nine bits. Only swapping the last pair still costs ten, at 514 addresses."
    if i==60:
        assert all(bool(v[0])==(len({a,b,c})<3) for (_,a,b,c),v in rows)
        code={tuple(d[k,(x+1)%3,x,(x+2)%3][1] for x in range(3))for k in range(8)}
        assert len(code)==5 and len({v[:2]for v in code})==4
        return "All three blockers must differ to close every detour. The three direct questions distinguish five states. Keeping the first two distinguishes only four."
    if i==62:
        assert all([j for (k,j),v in rows if k==m and 2*m+1 in v[1:]]==[m+1]for m in range(2,21))
        assert d[16,17]==[2,33,64] and d[16,16]==[1,64]
        return "At m = 16 only a 17-entry cut lets 33 replace 64. The alternative works at m+1 in every tested size."
    if i==63:
        assert all(len(q)==16 and v[0]==4 and v[2]==3 for q,v in rows)
        freq=Counter(v[1] for _,v in rows)
        return f"All 1,949 listed schedules have minimum distance four. Dropping the first entry always cuts it to three. The number of closest pairs ranges from {min(freq)} to {max(freq)}."
    if i==67:
        assert d[16,][::3]==[1,2,0] and all(len(set(v[::3]))==3 for v in d.values())
        assert all(all(not a&b for a,b in combinations(v[2::3],2))for v in d.values()) and all(m&2 for m in d[16,][1::3])
        return "The clean trit separates the designs at all twelve sizes. One loss can collapse all three scores to one at m = 16. The fixed 20-mark score keeps the loss sets disjoint."
    if i==68:
        assert all(v[16]==408 and 0<=v[33]<=408 for _,v in rows)
        assert d[0,16][1]==49 and d[0,16][18]==32 and d[0,16][33]==391
        def price(v):return min(j for j in (v[33],v[50])if j>=0)+1
        less=[c for c,v in rows if price(v)<409]
        return f"All 136 prescribed layouts reach address 408. Allowing both alternating orders and earlier joins, {len(less)} pairs fit in fewer slots. Pair 0 and 16 fits in {price(d[0,16])}."
    raise ValueError(i)
