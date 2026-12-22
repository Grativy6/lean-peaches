"""Independent finite checks over ordered books, including empty survivors."""
from itertools import combinations, permutations

def weighted(xs):
    return sum(2 - x % 2 for x in xs) % 5

def bounded(xs, d):
    tags = tuple(1 + x % d for x in xs)
    if tags and tags[-tags[-1]:] == (tags[-1],) * tags[-1]:
        return (len(xs) - tags[-1]) % (2 * d)
    return 2*d + len(xs) % (d+1)

def code(a):
    return 1 + a - (1 << (a.bit_length()-1)) if a else 1

def unlimited(xs):
    k = code(xs[-1]) if xs else 1
    if k <= len(xs) and all(code(v) == k for v in xs[-k:]):
        return 2 * (len(xs) - k)
    return 2 * len(xs) + 1

def witness(z, k, d=None):
    if d is None:
        first = (sum(z) + k).bit_length()
        return z + tuple((1 << e) + k - 1 for e in range(first, first+k))
    return z + tuple(k-1 + d * (sum(z)+1+i) for i in range(k))

def check():
    books = pairs = checks = examples = 0
    for n in range(7):
        for z in permutations(range(6), n):
            books += 1
            v = unlimited(z)
            assert v <= 2*n + 1
            for m in range(n):
                for y in combinations(z,m):
                    pairs += 1
                    assert v != unlimited(y)
                    checks += 1
                    if n-m <= 2:
                        assert weighted(z) != weighted(y)
                        checks += 1
                    for d in range(n-m,7):
                        assert bounded(z,d) != bounded(y,d)
                        checks += 1
            for k in (*range(1,9), 42, 137):
                x = witness(z,k)
                assert len(set(x)) == n+k and x[:n] == z and len(x) == n+k
                assert unlimited(x) == 2*n != v
                examples += 1
            for d in range(1,7):
                assert 0 <= bounded(z,d) < 3*d+1
                for k in range(1,d+1):
                    x = witness(z,k,d)
                    assert len(set(x)) == n+k and x[:n] == z and len(x) == n+k
                    assert bounded(x,d) == n % (2*d) != bounded(z,d)
                    if d == 2:
                        assert weighted(x) == (weighted(z)+2) % 5 != weighted(z)
                    examples += 1
    print(f"{books} books, {pairs} strict subsequences, {checks} detection checks.")
    print(f"{examples} witness books passed, including unlimited losses 42 and 137 for every survivor.")
if __name__ == "__main__":
    check()
