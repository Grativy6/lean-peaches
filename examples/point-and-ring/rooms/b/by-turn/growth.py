"""Check the fixed-size polynomial argument by direct closed-set tests.
The large-n statement is proved in growth.md, independently of this run.
"""
from math import comb
from itertools import combinations
from turns import Book


def fixed(n,h,k):
    cells=[(a,b) for a in range(1,n+1) for b in range(1,n+2-a)]
    # The closure of a set is unchanged precisely when every omitted
    # point is dominated by at most k of the occupied points.
    masks=[sum(1<<j for j,(u,v) in enumerate(cells) if a<=u and b<=v)
           for a,b in cells]
    answer=0
    for group in combinations(range(len(cells)),h):
        m=sum(1<<i for i in group)
        if all(m>>j&1 or (test&m).bit_count()<=k for j,test in enumerate(masks)):
            answer+=1
    return answer


def difference(seq):
    return [b-a for a,b in zip(seq,seq[1:])]


def small():
    for k in range(3):
        for h in range(1,4):
            data=[fixed(n,h,k) for n in range(2*h,2*h+2*k+4)]
            print("k",k,"h",h,"from",2*h,data)
            for _ in range(2*k+1):
                data=difference(data)
            assert not any(data)
    for n in range(4,11):
        f=fixed(n,2,1)
        # The full interval would be forced by any two others. If it
        # is one of the two, every omitted interval meets at most one.
        expected=comb(n+1,2)-1
        assert f==expected
    print("two-cell closed sets agree with one free interval plus the full one")


def scale():
    for n in [10,20,40,80,137]:
        book=Book(n,3)
        ratio=book.total/4**book.N
        print("n",n,"bits",book.bits,"extra",book.bits-2*book.N,
              "normalized count divided by n²",round(ratio/(n*n),12))
    n=137
    hidden=2**(2*n-5)*4**comb(n-3,2)
    assert hidden==1<<18091
    print("simultaneous policy conditional lower", (hidden-1).bit_length())


if __name__=="__main__":
    small()
    scale()
