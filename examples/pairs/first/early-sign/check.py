"""Integer polynomial pivots by exact operations on columns. Python 3.11+."""
from itertools import product
from pathlib import Path
import sys, subprocess

HERE = Path(__file__).resolve().parent
def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def pivot_generators(points, slopes):
    """Compute each pivot after imposing the earlier zeros.

    Columns generate the row outputs in the two monomial bases of
    degrees below the number of points. At stage r, the remaining
    columns span the outputs satisfying all earlier zeros.
    """
    n = len(points)
    columns = [[s * x**j for s, x in zip(factors, points, strict=True)]
               for factors in ([1]*n, slopes) for j in range(n)]
    result = []
    for r in range(n):
        check(all(not any(c[:r]) for c in columns), 'earlier zero')
        # Exchange columns and subtract whole multiples. Both operations
        # are invertible over Z. End with a single nonzero pivot in row r.
        a = columns.pop()
        for k,b in enumerate(columns):
            while b[r]:
                q = a[r] // b[r]
                a,b = b,[x-q*y for x,y in zip(a,b,strict=True)]
            columns[k] = b
        check(a[r] and all(not b[r] for b in columns), 'rank')
        result.append(abs(a[r]))
    return result


def order(x,p):
    check(x>0,'zero generator')
    count=0
    while x%p==0:
        x//=p
        count+=1
    return count


def profile(p,k,s,subset,down):
    points = [p*i for i in subset]
    base = p**(k-1-s)
    slopes = [(-base if down else base) if i==k else base*(1+(i+1)*p)
              for i in subset]
    gen = pivot_generators(points,slopes)
    exponents = [order(x,p) for x in gen]
    return exponents,sum(v*p**(k-i) for i,v in zip(subset,exponents,strict=True))


def all_masks(p,k,s):
    for mask in range(1<<(k+1)):
        slots = [j for j in range(k+1) if mask & (1<<j)]
        reports = [profile(p,k,s,slots,f) for f in (False,True)]
        yield slots,reports


def panel():
    for s,expected in [(0, [(0,0),(0,0),(0,0),(17,17),(0,0),(1,1),(1,1),(19,18)]),
                       (1, [(0,0),(0,0),(0,0),(17,17),(0,0),(1,0),(1,0),(18,17)])]:
        actual = [tuple(score for v,score in pair) for _,pair in all_masks(17,2,s)]
        check(actual==expected, actual)
        print('p=17 scale',s,'in mask order',actual)
    # Exact overlap constraints over all 64 ordered pairs of subsets.
    def valid(t):
        base = [0,0,0,17,0,1,1,19]
        row = base[:-1]+[t]
        for i,j in product(range(8),repeat=2):
            def difference(values):
                return values[i|j] - values[i] - values[j] + values[i&j]
            if not 0<=difference(row)<=difference(base):
                return False
        return True
    check([i for i in range(101) if valid(i)]==[18,19], 'overlap')
    for i in [18,19]:
        check(valid(i),i)


def calibration():
    tests = 0
    # k < p keeps each difference of selected point indices a unit at p.
    for p in (3,5,7,11,17):
        for k in range(1,min(8,p-1)+1):
            for s in range(k):
                first = k+1
                for subset,(pos,neg) in all_masks(p,k,s):
                    end = k in subset
                    r = len(subset)-end
                    if r>k-s:
                        continue
                    expected = list(range(r))
                    check(pos[0]==expected+([r] if end else []),(p,k,s,subset,pos))
                    check(neg[0]==expected+([min(r,k-s-1)] if end else []),(p,k,s,subset,neg))
                    if pos[1]!=neg[1]:
                        check(end and pos[1]==neg[1]+1,'gap')
                        first=min(first,r)
                    tests+=1
                check(first==k-s,(p,k,s,first))
    print(f'PASS {tests:,} panel pairs in the one-factor range at five odd primes.')


def doubled():
    for a in range(1,4097):
        observed=[pivot_generators([0,2*a],[3,sign])[-1] for sign in (1,-1)]
        check(observed==[2,4 if a%2==0 else 2],(a,observed))
    print('PASS 4,096 even gaps. Equal images precisely at twice an odd number.')


if __name__=='__main__':
    subprocess.run([sys.executable,'-B',str(HERE/'original/check.py')],check=True)
    panel()
    calibration()
    doubled()
