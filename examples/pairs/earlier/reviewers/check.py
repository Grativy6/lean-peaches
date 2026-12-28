"""First enumerate complete circular draws, then optimize over subsets."""
from itertools import product
from collections import Counter
from compare import run,stream

def fusion():
    pack=lambda e,x:(e+x)**2+x
    small=range(3)
    offers=list(product(range(2),small))
    for g in product(small,repeat=3):
        code=g[0]+3*g[1]+9*g[2]
        for a,c in product(small,repeat=2):
            for (e,x),(f,y),(d,z) in product(offers,repeat=3):
                left=g[a]==x
                right=g[y]==c
                offer=(e,x)==(d,z) and pack(d,z)==pack(f,y)
                yield 0,code,3*a+c,3*e+x,3*f+y,3*d+z,int(left),int(right),int(offer),int(left and offer and right)

def triangles():
    def pairs(m):return {(a,b)for a,b in product(range(2),repeat=2)if m>>(2*a+b)&1}
    tables=list(map(pairs,range(16)))
    for a,b,c in product(range(16),repeat=3):
        ring=[tables[a],tables[b],tables[c]]
        local=bool(ring[0]) and all({y for x,y in ring[i-1]}=={x for x,y in ring[i]} for i in range(3))
        seen=[set()for _ in ring];count=0
        for word in product(range(2),repeat=3):
            edges=list(zip(word,word[1:]+word[:1]))
            if all(q in r for r,q in zip(ring,edges)):
                count+=1
                for reach,q in zip(seen,edges):reach.add(q)
        live=[sum(1<<(2*i+j)for i,j in q)for q in seen]
        yield 1,3,a,b,c,0,int(local),count,*live,int(local and count==0)

def draws(n,g):
    for row in product(range(2),repeat=n):
        old=extra=0
        for i,(x,y) in enumerate(zip(row,row[1:]+row[:1])):
            bit=1<<(2*i+x)
            if x^y==g>>i&1:old|=bit
            else:extra|=bit
        yield old,extra

def repairs():
    for n in range(1,8):
        bits=range(2*n)
        full=(1<<(2*n))-1
        sparse=[m for m in range(full+1) if m.bit_count()<=3]
        for g in range(1<<n):
            if n<=5 or g in (0,1<<(n-1)):pool=range(full+1)
            elif g.bit_count()%2:pool=sparse
            else:continue
            histories=list(draws(n,g))
            results={}; prices={}
            for m in pool:
                count=old=extra=0
                for supported,need in histories:
                    if need&m==need:
                        count+=1
                        old|=supported
                        extra|=need
                good=old==full and extra==m
                results[m]=(count,old,extra,int(good))
                prices[m]=(m.bit_count(),1) if good else (2*n+1,0)
            # Every sub-menu is present. Combine two disjoint sets of sub-menus
            # at a time so a smallest repair is counted exactly once.
            for i in bits:
                b=1<<i
                for m in pool:
                    if m&b:
                        p,q=prices[m];u,v=prices[m^b]
                        if u<p:prices[m]=(u,v)
                        if u==p:prices[m]=(p,q+v)
            for m in pool:
                p,q=prices[m]
                yield 2,n,g,m,0,0,*results[m],p if q else -1,q

def build():
    yield from fusion()
    yield from triangles()
    yield from repairs()

def control(rows):
    hist=Counter(x[0]for x in rows)
    data={x[:6]:x[6:]for x in rows if x[0]!=2 or x[1]==3}
    # Identity map, successful local steps, same middle name, different draw.
    assert data[0,21,4,1,4,1]==(1,1,0,0)
    assert data[0,21,4,1,1,1]==(1,1,1,1)
    kinds=Counter()
    prices=Counter()
    for row in rows:
        tag,n,g,m,c,_,*v=row
        if tag==1 and v[0]:
            kinds['lost'if not v[1]else 'all'if tuple(v[2:5])==(g,m,c)else 'some']+=1
        if tag==2:
            count,old,extra,support,price,ways=v
            prices[price]+=1
            if g.bit_count()%2:
                assert price in (-1,3,4)
                if m.bit_count()==1:assert count==1 and not support
                if m==(1<<(2*n))-1 and n>=3:assert (price,ways)==(3,n*(n-1)*(n-2)//3)
            else:assert price==0 and ways==1
    assert kinds=={'lost':4,'some':236,'all':165}
    assert data[2,3,4,1,0,0]==(1,40,1,0,-1,0)
    assert data[2,3,4,25,0,0]==(4,63,25,1,3,1)
    assert data[2,3,4,15,0,0][-3:]==(1,4,1)
    assert data[2,3,4,63,0,0][-2:]==(3,2)
    assert data[2,3,0,1,0,0][-3:]==(0,0,1)
    print('PASS cases',sorted(hist.items()),'locally compatible triangles',sorted(kinds.items()))
    print('Minimum purchased pairs by menu',sorted(prices.items()))
    print('REJECT the same middle name from a different draw. Both local steps still pass.')
    print('REJECT a single draw as support for all permitted pairs. One addition leaves four pairs unused.')
    print('REJECT assuming three additions always suffice under a restricted menu. Two double links can require four.')
    print('REJECT more permissions always preserve support. A new pair can have no witness even on a consistent ring.')

spec=dict(run='Every permitted pair · Room A · #164 and #165',date='28 Dec 2026',
 question='How many new permissions make every allowed pair part of a complete draw?',
 scope='Fixed draw identity, named seats with binary values and one directed pair table per link. Initial rules copy or flip. A menu lists optional extra ordered pairs. No deletions.',
 python='Check the packed middle occurrence, enumerate complete assignments, record the actual pairs used and minimize cost over subsets of each available menu.',
 rust='Check one common draw and middle witness. Multiply relation matrices and use complementary paths. Price repairs by alternating triples or two complete double additions in changed coordinates.',
 shared='Both readers use the same fixed order, menu, pair encoding and witness scope. Both implementations came from Room A. Distinct allowed pairs can have different complete witnesses.',
 finding='One addition makes an odd conflict consistent but leaves unsupported pairs. With all additions allowed, three suffice for every pair from three seats up. A restricted menu may force four or admit no repair.',
 breakdown='Bounded fusion offers, every triple of binary pair tables, all signed rules and all menus at lengths one through five, plus longer controls at six and seven.',
 limits='The repair price applies to the stated same-or-different starting tables. A matched draw identifier still needs independent provenance. Permissions are mathematical alternatives.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,6)
