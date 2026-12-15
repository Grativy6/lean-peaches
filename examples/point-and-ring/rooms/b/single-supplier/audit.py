"""Actual single-supplier inputs, independent counts, exact endpoint tests."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
from random import Random
import platform
from paths import all_shapes, catalan, count, down, kill_zero, norm2, shape, uniform, up, walk, word
from exclusive import Update, old_shape, realize, table, answer, project
from direct import individuals

HERE=Path(__file__).resolve().parent


def inequalities():
    # One uniform Schur vector for c >= 3. All positions after 8 have
    # identical checks. Test the diagonal-at-origin correction separately.
    v=[100,37,22,13,9]+[8]*9
    for p in (2,3):
        vals=[]
        for i in range(10):
            val=sum(comb(2*p,p+j-i)*v[j] for j in range(max(0,i-p),i+p+1))
            if i==0:
                val=3*(val-v[0])+(p==3)*v[0]
            assert 2**p*val<=9**p*v[i]
            vals.append(val)
        print("Schur c=3 p",p,"majorant",vals)
    for ell in (2,3):
        def B(r):
            return r**(ell-2)*(1+r-1/(1+r)**ell)**2+r**(ell+1)/(1-r)
        assert B(Q(1,3))<Q(2,3)
        cutoff=4-ell
        assert B(Q(1,2))*(uniform(cutoff,3)/Q(9,2)**cutoff)**2<Q(1,2)
        print("B",ell,B(Q(1,3)),B(Q(1,2)))
    f=(1,)
    for p in range(3):
        assert f[0]==uniform(p,3)
        x=down(f,3)
        assert norm2(x,3)==(1,39,840)[p]
        assert norm2(x,3)<Q(9,2)**(2*p+1)/2
        if p==1:
            assert norm2(down(x,3),3)==84<Q(9,2)**4/2
        f=down(kill_zero(up(f)),3)
    assert uniform(7,3)==19323<Q(9,2)**6*Q(19,8)
    print("endpoint inequalities confirmed")


def shape_tests():
    ntests=0
    for d in range(10):
        for c in [2,3,4,9]:
            pattern=tuple(range(1,d+1))
            g=uniform(d,c)
            if c==2:
                assert g==comb(2*d,d)
            top=0
            for z in all_shapes(d):
                ntests+=1
                assert shape(word(z))==z
                price=count(z,c)
                assert price==walk(word(z),c)
                if c>=3:
                    assert (price==g)==(z==pattern) and price<=g
                top=max(top,price)
            if c==2:
                print(d+1,"links, three contributors, full",g,"best",top)
    print(ntests,"independent shape and projected walk comparisons")


def codecs():
    # Minimal lists per contributor must be disjoint, and taking those
    # lists as logs is always enough to realize every answer pattern.
    intervals=[(i,j) for i in range(4) for j in range(i,4)]
    choices=individuals(4)
    for m in [3,4]:
        profiles=[defaultdict(set) for _ in range(3)]
        cases=0
        def logs(k,used,items):
            if k==m:
                if used:
                    yield items
                return
            for signal,mask in choices:
                if mask&used==0:
                    yield from logs(k+1,used|mask,items+[(signal,mask)])
        for items in logs(0,0,[]):
            cases+=1
            support=table(4,m,[(i,j,owner) for owner,(_,mask) in enumerate(items)
                               for k,(i,j) in enumerate(intervals) if mask>>k&1])
            original=project(support,1)
            for h,lost in enumerate([0,1,3]):
                code=Update(original,m,lost)
                label=code.encode(support)
                read=code.decode(label)
                assert read==project(support,2-h,lost)
                profiles[h][original].add(label)
                up=cases%16
                assert answer(read,up,3^lost)==any(row>>up&1 for row,_ in items[2:])
        counts=[max(map(len, by_old.values())) for by_old in profiles]
        assert counts==([20,20,14] if m==3 else [51,51,14])
        assert sum(map(len,profiles[0].values()))==(17643 if m==3 else 53588)
        print("roster",m,"distinct minimal input tuples",cases,"trips",3*cases,"max",counts)
    rng=Random(20261215)
    checked=0
    for _ in range(400):
        n,m=rng.randint(2,10),rng.randint(3,7)
        records=[(i,j,rng.randrange(m)) for j in range(n) for i in range(j+1)
                 if not rng.randrange(3)]
        support=table(n,m,records)
        original=project(support,1)
        for lost in range(1<<m):
            if lost.bit_count()>2:
                continue
            book=Update(original,m,lost)
            assert book.decode(book.encode(support))==project(support,2-lost.bit_count(),lost)
            checked+=1
    print(checked,"varied round trips, every set of up to two names on each input")


def long():
    d=136
    for m in [3,4,5]:
        z=tuple(range(1,d+1)) if m>3 else (1,2)+tuple(2+2*(i//2) for i in range(1,d-1))
        c=m-1
        k=count(z,c)
        assert k==walk(word(z),c)
        assert uniform(d,c)==count(tuple(range(1,d+1)),c)
        print("137 links",m,"people",k,"updates", (k-1).bit_length(),"bits",
              "full shape",uniform(d,c))
        for rank in (0,k//2,k-1):
            for lead in (0,m-1):
                support=table(d+1,m,realize(z,m,rank,lead))
                for lost in (0,1<<lead):
                    code=Update(old_shape(z,lead),m,lost)
                    assert code.encode(support)==rank
                    assert code.decode(rank)==project(support,2-lost.bit_count(),lost)
    n=137
    both=table(n,3,[(i,i,i%2) for i in range(n)])
    code=Update(project(both,1),3,3)
    assert code.size==catalan(n)
    print("two known",code.size,"updates",code.bits,"bits")
    for rank in (0,code.size//2,code.size-1):
        signal=code.decode(rank)
        records=[(i,i,i%2) for i in range(n)]
        for j,row in enumerate(signal):
            for i in range(j):
                if row[i] and not row[i+1] and not signal[j-1][i]:
                    records.append((i,j,2))
        support=table(n,3,records)
        assert code.encode(support)==rank and project(support,0,3)==signal
    print("actual long logs and upgrades verified")


if __name__=="__main__":
    print("Python",platform.python_version())
    inequalities()
    shape_tests()
    codecs()
    long()
    for p in [HERE/"paths.py",HERE/"exclusive.py",HERE/"three.py",HERE/"audit.py",
              HERE.parent/"two-departures"/"refresh.py",HERE.parent/"two-departures"/"direct.py",
              HERE.parent/"two-departures"/"price.py"]:
        print(p.name,sha256(p.read_bytes()).hexdigest())
