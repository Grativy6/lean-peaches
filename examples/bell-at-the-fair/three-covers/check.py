"""Independent binary-ledger census and checks. Python 3.11+, no downloads."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit('Assertions required.')


def ledgers(m, ring):
    """Start with every sales word. Index the actual fault and half its total."""
    n=m if ring else m+1
    book={}
    for row in range(1 << n):
        equal = ~(row ^ ((row >> 1) | ((row & 1) << (n-1)))) & ((1 << m)-1)
        if equal.bit_count()!=1:
            continue
        j=equal.bit_length()-1
        s=(row >> j) & 1
        assert (j,s) not in book
        book[j,s]=row
    assert set(book)==set(product(range(m),range(2)))
    return book


def flags(m, ring, book):
    n=m if ring else m+1
    result=[]
    for s in (0,1):
        open_mask=[]
        for mask in range(1 << m):
            lo,hi=(1<<n)-1,0
            for j in range(m):
                if mask>>j & 1:
                    x=book[j,s]
                    lo &= x
                    hi |= x
            open_mask.append(lo==0 and hi==(1<<n)-1)
            assert (lo==hi)==(mask.bit_count()==1)
        result.append(open_mask)
    # Complementing sales lets the same census serve both announcements.
    assert result[0]==result[1]
    return result[0]


def seven(ok):
    """Every ordered triple of subsets, without assuming optimality or width."""
    pool=range(128)
    found=set()
    for a,b,c in product(pool, repeat=3):
        if ok[a&b] and ok[a&c] and ok[b&c] and (a&b&c).bit_count()==1:
            found.add((a,b,c))
    rotations=set()
    for x in range(7):
        excluded=[(1<<((x+2*h+1)%7)) | (1<<((x+2*h+2)%7)) for h in range(3)]
        rotations.update(permutations(127^z for z in excluded))
    assert found==rotations
    assert Counter((a&b&c).bit_length() for a,b,c in found)==Counter({i:6 for i in range(1,8)})
    print('PASS all',128**3,'ordered triples. Exactly',len(found),'solutions, one common sign and six visit orders each.')


def five_wide(m,ok):
    # At width five each mask contains the common fault and at least two
    # alternatives for each of the two other omissions. There is no room for
    # extras. Count ordered disjoint pairs of alternative locations per visit.
    counts=[]
    for x in range(m):
        pairs=[(1<<i)|(1<<j) for i,j in combinations(range(m),2)
               if x not in (i,j) and ok[(1<<x)|(1<<i)|(1<<j)]]
        count=0
        for a,b,c in product(pairs,repeat=3):
            if (a&b) or (b&c) or (c&a):
                continue
            u=(1<<x)|a|b
            v=(1<<x)|b|c
            w=(1<<x)|c|a
            assert ok[u&v] and ok[v&w] and ok[u&w] and u&v&w==1<<x
            count+=1
        counts.append(count)
    return counts


def weave(m,d):
    return [((1<<(2*d+1))-1) ^ (3<<(2*i+1)) for i in range(d)]


def check_subsets(m,d,ok):
    masks=weave(m,d)
    assert all(a.bit_count()==2*d-1 for a in masks)
    for selected in range(1<<d):
        keep=(1<<m)-1
        for i,a in enumerate(masks):
            if selected>>i & 1:
                keep &= a
        if selected==(1<<d)-1:
            assert keep==1
        else:
            assert ok[keep]
    return 1<<d


def silent(m,ring,book):
    n=m if ring else m+1
    def picture(j,r):
        return frozenset([j,(j+1)%m] if r else [j])
    full,pairs=defaultdict(list),defaultdict(list)
    for j,s,a,b in product(range(m),range(2),range(2),range(2)):
        third=(a+b+s)%2
        reports=tuple(picture(j,r) for r in (a,b,third))
        full[reports].append(book[j,s])
        for h in range(3):
            pairs[h,reports[:h]+reports[h+1:]].append(book[j,s])
    assert len(full)==m*8 and all(len(rows)==1 for rows in full.values())
    assert len(pairs)==m*12
    for group in pairs.values():
        assert len(group)==2 and group[0]^group[1]==(1<<n)-1
    return len(full),len(pairs)


def run():
    histories,groups,subsets=0,0,0
    for m in range(3,18):
        for ring in ([False,True] if m%2 else [False]):
            book=ledgers(m,ring)
            ok=flags(m,ring,book)
            if m==7:
                print('Ring' if ring else 'Line')
                seven(ok)
            counts=five_wide(m,ok)
            if m in (7,16,17):
                print('Ring' if ring else 'Line',m,'signs, width 5, ordered solutions',sum(counts))
            if m==17 and ring:
                print('For each of seventeen common positions:',counts)
            assert (sum(counts)>0)==(m>=7)
            for d in range(1,(m-1)//2+1):
                subsets+=check_subsets(m,d,ok)
            a,b=silent(m,ring,book)
            histories+=a
            groups+=b
    print('PASS',subsets,'subsets of constructed reports, 3 to 17 signs.')
    print('PASS',histories,'silent histories and',groups,'two-view classes. Every class is a complementary pair.')
    good={(a,b) for a,b in product(range(2),repeat=2) if a==0 and b==1}
    bad={(a,b) for a,b in product(range(2),repeat=2) if a==1 and b==1}
    assert len(good)==len(bad)==1 and good!=bad
    print('Requested widths 01:',good,'Duplicated second width:',bad,'Same count, different witness.')


if __name__=='__main__':
    run()
