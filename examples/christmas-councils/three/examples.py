"""Independent list join and scope checks. Python standard library only."""
from collections import Counter
from itertools import product

def require(condition, context):
    if not condition:
        raise AssertionError(context)

bits = (0, 1)
pairs = list(product(bits, repeat=2))
tables = [frozenset(p for i, p in enumerate(pairs) if m & (1 << i)) for m in range(16)]
draws = list(product(bits, repeat=3))

def inspect(rows):
    p, q, r = rows
    local = all(rows) and all({y for x, y in rows[i-1]} == {x for x, y in rows[i]}
                              for i in range(3))
    valid = [(a,b,c) for a,b,c in draws if (a,b) in p and (b,c) in q and (c,a) in r]
    path = {(a,c) for a,b in p for u,c in q if b == u}
    require(bool(valid)==any((c,a) in r for a,c in path), rows)
    missing = [s - {(w[i],w[(i+1)%3]) for w in valid} for i,s in enumerate(rows)]
    for i,s in enumerate(rows):
        pathback = {(a,b) for b,c in rows[(i+1)%3] for d,a in rows[i-1] if d==c}
        require(missing[i] == s - pathback, rows)
    odd = all(t in (tables[6],tables[9]) for t in rows) and rows.count(tables[6])%2 == 1
    require((local and not valid)==odd, rows)
    return local, valid, any(missing)

def binary():
    counts=Counter()
    for rows in product(tables,repeat=3):
        local,valid,lost=inspect(rows)
        if local:
            counts[len(valid),lost] += 1
            if not valid:
                print('No draw:', ' / '.join('different' if t==tables[6] else 'same' for t in rows))
    a=sum(counts.values())
    b=counts[0,True]
    c=sum(n for (k,lost),n in counts.items() if k and lost)
    d=sum(n for (k,lost),n in counts.items() if not lost)
    require((a,b,c,d)==(405,4,236,165), counts)
    print('4096 triples. Matching nonempty lists:',a)
    print('None:', b, 'Some, with lost pairs:',c, 'All pairs preserved:',d)
    print('Draw count | Lost pairs | All pairs survive')
    for k in range(9):
        print('%10d | %10d | %10d' % (k,counts[k,True],counts[k,False]))

def scope_check():
    # Every assignment of three named fields to subsets of the three reviewers.
    bad=0
    for scopes in product(range(8),repeat=3):
        private=[scopes[i] & scopes[(i+1)%3] & ~scopes[i-1] for i in range(3)]
        if not all(private):
            continue
        bad+=1
        x,y,z=[m & -m for m in private]
        p,q,r=scopes
        rows = [{w & p for w in range(8) if bool(w&x)==bool(w&z)},
                {w & q for w in range(8) if bool(w&x)==bool(w&y)},
                {w & r for w in range(8) if bool(w&y)!=bool(w&z)}]
        require(all(rows),scopes)
        for i,s in enumerate(rows):
            require({w&scopes[i-1] for w in s}=={w&scopes[i] for w in rows[i-1]},scopes)
        require(not any(all(w&s in t for s,t in zip(scopes,rows)) for w in range(8)),scopes)
    require(bad==6,bad)
    print('512 scope triples on three named fields. All six private triangles reproduced.')

def policies():
    good=0
    for mask in range(256):
        legal = {w for i,w in enumerate(draws) if mask & (1<<i)}
        sides = [{(w[i],w[(i+1)%3]) for w in legal} for i in range(3)]
        reconstructed = {w for w in draws if all((w[i],w[(i+1)%3]) in sides[i] for i in range(3))}
        mixed = all((a,b,c) in legal for a,b,z in legal for x,u,c in legal for v,y,d in legal
                    if b==u and a==v and c==d)
        require(mixed==(legal==reconstructed),mask)
        good+=mixed
    print('256 binary policies. Recoverable from three pair projections:',good)
    require(good==166,good)

if __name__=='__main__':
    binary()
    scope_check()
    policies()
