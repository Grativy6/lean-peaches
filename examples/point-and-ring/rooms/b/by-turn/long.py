"""Forward count, independent closed-set count, and full length examples."""
from math import comb
from hashlib import sha256
from random import Random
from turns import Book,brute_size,answer


def forward(n,m):
    # Histogram of the two furthest left-endpoint positions. Grow a row.
    q=m+1
    p=[q**j for j in range(n+1)]
    f=[[1]]
    for j in range(1,n+1):
        all_le=[0]
        for row in f:all_le.append(all_le[-1]+sum(row))
        after=[]
        for a in range(j+1):
            line=[]
            partial=0
            for b in range(a+1):
                if a<j:partial+=f[a][b]
                n1=p[j-b]*partial
                n2=p[j-b-1]*all_le[b+1] if a>b else 0
                line.append(n1+n2)
            after.append(line)
        f=after
    size=n*(n+1)//2
    return sum(map(sum,f))+sum((-1)**k*comb(m,k)*(q-k)**size for k in range(1,m+1))


def lower(n,m):
    # The all-clock family includes arbitrary permanent edges across a cut.
    size=n*(n+1)//2
    split=(n+1)**2//4
    return (m+2)**split*(m+1)**(size-split)-(m+1)**size


def price(n,m):
    book=Book(n,m)
    assert book.total==forward(n,m)
    if n<=5:
        assert book.total==brute_size(book.line,m)
        clocks=brute_size(book.line,m,True)
        assert clocks>=book.total and clocks>=lower(n,m)
        print(n,"links",m,"people",book.total,book.bits,"all clocks",clocks,(clocks-1).bit_length())
    else:
        print(n,"links",m,"people",book.total.bit_length(),"bits, all clocks lower",
              (lower(n,m)-1).bit_length())
    return book


def long_book():
    n,m=137,3
    book=price(n,m)
    assert book.bits==18919 and book.N==9453
    assert book.ordinary.bit_length()==18906
    print("book size in hex, SHA256",sha256(hex(book.total).encode()).hexdigest())
    rng=Random(137)
    short=(1,2,4)
    scattered=[0,0,0]
    for (i,j),bit in book.line.bit.items():
        if rng.randrange(9)==0:
            owner=rng.randrange(3)
            scattered[owner]|=bit
            if rng.randrange(120)==0:scattered[(owner+1)%3]|=bit
    trials=[short,scattered,[book.line.names]*3]
    for index,raw in enumerate(trials):
        code=book.encode(raw)
        decoded=book.decode(code)
        assert book.encode_table(decoded)==code
        for h in range(12):
            veto=[rng.randrange(4) for _ in range(book.N)]
            live=rng.getrandbits(n)
            if h==0:live=0
            if h==1:live=book.line.links
            omitted=1<<rng.randrange(book.N)
            expected=any((1<<k)!=omitted and up&live==up and
                         any(x>>k&1 and veto[k]!=i for i,x in enumerate(raw,1))
                         for k,up in enumerate(book.line.required))
            assert answer(book.line,decoded,veto,live,omitted)==expected
        print("full trip",index,"code bits",code.bit_length(),"payload bytes",len(code.to_bytes((book.bits+7)//8,"big")),
              "12 raw comparisons")


if __name__=="__main__":
    for m in (2,3,4,17,137):price(4,m)
    for n in (1,2,3,5):price(n,3)
    long_book()
