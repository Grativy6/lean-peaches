"""Independent finite check. Build all subsets from the literal weight lists."""
from itertools import combinations
from math import isqrt


def ensure(ok, context):
    if not ok:
        raise ValueError(context)


def design(weights):
    # No inverses or binary rank formula. Use actual selections of weights.
    out = {}
    for r in range(len(weights)+1):
        for choice in combinations(weights, r):
            x = sum(choice)
            ensure(x not in out, ('duplicate', weights, x))
            out[x] = choice
    return out


def primes(n):
    table = bytearray([1]) * (n+1)
    table[0] = table[1] = 0
    for p in range(2, isqrt(n)+1):
        if table[p]:
            for k in range(p*p, n+1, p):
                table[k] = 0
    return table


def model(e):
    base = [2**i for i in range(e+2)]
    return [[2,3]+base[2:], base[:-2]+[base[-2]+1,base[-1]+1], base[:-1]+[base[-1]+2]]


def report(size, error):
    # Absence has its own symbol. It cannot turn into a numeric response.
    return {None} if size is None else set(range(max(0, size-error), size+error+1))


def main():
    tests = cases = common = 0
    print("weights  totals  exact  all-present  one-error  prime wins  first common prime")
    for n in range(4, 17):
        e = n-2
        m = 1 << e
        T = 4*m+1
        designs = model(e)
        tables = list(map(design, designs))
        ensure(all(sum(row)==T for row in designs), n)
        prime = primes(T)
        if e == 3:
            p, q, r = [{t for t in d if prime[t]} for d in tables]
            ensure(p == q and r == p-{17} and 17 in p, 'prime reports')
            ensure([d.get(17) for d in tables]==[(2,3,4,8),(17,),None], 17)
        seen = [[report(size,err) for size in [*range(n+1),None]] for err in range(n+2)]
        exact, shared, noisy, marked = [], [], [[] for _ in seen], []
        residues = set()
        for t in range(T+1):
            cases += 1
            sizes = tuple(len(row[t]) if t in row else None for row in tables)
            x = min(t, T-t)
            inside = m < x < 2*m and x%8 == 1
            low = [x if x%4==0 else x-2 if x%4==1 else x-1,
                   x-int(x>m), x]
            for i, z in enumerate(low):
                if x == [1,m,2*m][i]:
                    ensure(t not in tables[i], (n,i,t,'gap'))
                    continue
                target = z if x == t else (1 << n)-1-z
                actual = sum(1<<j for j,w in enumerate(designs[i]) if w in tables[i][t])
                ensure(target==actual,(n,i,t,'mask'))
            for err, answers in enumerate(seen):
                a,b,c = (answers[-1 if k is None else k] for k in sizes)
                success = a.isdisjoint(b) and a.isdisjoint(c) and b.isdisjoint(c)
                if success:
                    noisy[err].append(t)
                expected = (x == 2*m and 2*err<e) or (err == 0 and inside)
                ensure(success == expected,(n,t,err,sizes))
                tests += 1
            if len(set(sizes))==3:
                exact.append(t)
                if prime[t]:
                    marked.append(t)
                if None not in sizes:
                    shared.append(t)
                    for q in range(1,n+2):
                        if len({k%q for k in sizes})==3:
                            residues.add(q)
            if prime[t]:
                ensure((len(set(sizes))==3) == (t==2*m+1 or (m<t<2*m and t%8==1)),(n,t,'prime'))
        ensure(exact == noisy[0] and len(exact) == 2+2*(m//8), (n, 'exact'))
        ensure(len(shared)==2*(m//8), (n, 'shared'))
        ensure(all(bool(xs)==(2*r<e) for r,xs in enumerate(noisy)), (n,'threshold'))
        ensure(residues==(set(range(3,n+2)) if n>=5 else set()), (n,'moduli',residues))
        ensure([len(t[m+1]) for t in tables]==[e,1,2],(n,'first'))
        if e>=3:
            ensure([row[2*m+8] for row in tables]==[(8,2*m),(1,2,4,2*m+1),(2,4,2*m+2)], (n,'fixed'))
        candidates = [t for t in shared if prime[t]]
        common += len(shared)
        print(f"{n:7d} {T+1:7d} {len(exact):6d} {len(shared):12d} {len(noisy[1]):10d} "
              f"{len(marked):11d} {str(candidates[0] if candidates else '-'):>19s}")
    print(f"PASS {cases:,} targets, {tests:,} target and radius pairs, {common:,} common exact wins.")
    print("Literal selections, inverse indices, prime reports, disjoint error sets and residue prices.")


if __name__ == "__main__":
    main()
