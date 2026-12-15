"""Independent per-turn exclusions with an additional global skipped turn.

A turn is encoded by its position in the same lexicographic order as
the shared four-link board. Source numbers are 1..m, zero means absent,
and m+1 denotes a forced response in the canonical table.
"""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"scope-change"))
from reader import Line


def raw_table(line,logs):
    m=len(logs)
    if m<2 or any(type(log)!=int or not 1<=log<=line.names for log in logs):
        raise ValueError("one nonempty mask per contributor, at least two people")
    result=[]
    for bit in line.bit.values():
        seen=[who for who,x in enumerate(logs,1) if x&bit]
        result.append(0 if not seen else seen[0] if len(seen)==1 else m+1)
    return tuple(result)


def always(line,m,table):
    if len(table)!=len(line.edges) or any(not 0<=x<=m+1 for x in table):
        raise ValueError("bad table")
    return sum(bit for bit,k in zip(line.bit.values(),table) if k==m+1)


def join_tables(m,first,second):
    return tuple(x if x==y or not y else y if not x else m+1
                 for x,y in zip(first,second,strict=True))


def answer(line,table,excluded,live,skip=0,offset=0,rate=1):
    if len(excluded)!=len(line.edges) or len(table)!=len(excluded):
        raise ValueError("one choice per turn")
    log=sum(1<<j for j,(x,d) in enumerate(zip(table,excluded)) if x and x!=d)
    return line.accepts(log,live,skip,rate,offset)


def usable_words(m,slots,unseen):
    """Words on 0..m containing each of a prescribed set of names."""
    if unseen>slots:return 0
    return sum((-1)**i*comb(unseen,i)*(m+1-i)**slots for i in range(unseen+1))


def no_stars(m,N,table=None,rank=None):
    """Enumeration of the all-optional words under the nonempty-log promise."""
    encode=table is not None
    left=list(range(1,m+1))
    old=[0]
    code=0
    cells=[]
    powers=[(m+1-j)**N for j in range(m+1)]
    for h in range(N):
        for j in range(len(left)+1):
            powers[j]//=m+1-j
        def words(u):
            return sum((-1)**i*comb(u,i)*powers[i] for i in range(u+1))
        same=words(len(left))
        fresh=words(len(left)-1) if left else 0
        block=len(old)*same
        if encode:
            x=table[h]
            if x in old:
                code+=old.index(x)*same
            else:
                code+=block+left.index(x)*fresh
        elif rank<block:
            i,rank=divmod(rank,same)
            x=old[i]
        else:
            i,rank=divmod(rank-block,fresh)
            x=left[i]
        if x in left:
            left.remove(x)
            old.append(x)
        cells.append(x)
    if left:raise ValueError("a required contributor has no turn")
    if encode:return code
    assert rank==0
    return tuple(cells)


def clock_closure(line,permanent):
    """Every corrected clock, with at most one named turn ignored."""
    # Remove every possible name *other* than the proposed turn itself.
    full=line.reach(permanent)
    for bit in line.bit.values():
        if bit&permanent:
            full &= line.reach(permanent^bit) | bit
    return full


def nominal_closure(line,permanent):
    """All original link masks and at most one named turn ignored."""
    full=permanent
    for (i,j),flag in line.bit.items():
        inside=sum(1 for (l,r),b in line.bit.items() if i<=l<r<=j and b&permanent)
        if inside>=2:full |=flag
    return full


def canonical(line,m,table,clocks=False):
    f=always(line,m,table)
    full=(clock_closure if clocks else nominal_closure)(line,f)
    return tuple(m+1 if full>>i&1 else x for i,x in enumerate(table))


def brute_size(line,m,clocks=False):
    """Small lines only. Enumerates 2^(n(n+1)/2) permanent sets."""
    N=len(line.edges)
    close=clock_closure if clocks else nominal_closure
    masks={close(line,s) for s in range(1,line.names+1)}
    return usable_words(m,N,m)+sum((m+1)**(N-s.bit_count()) for s in masks)


def preceding(j,w,powers):
    # previous cutoffs (a,b), row ends at j and w is after it
    old=[None]*j
    later=0
    for a in range(j-1,-1,-1):
        later+=powers[j-a-1]*sum(w[i][a] for i in range(a+1,j+1))
        ways=later
        line=[0]*(a+1)
        for b in range(a,-1,-1):
            ways+=powers[j-b]*w[a][b]
            line[b]=ways
        old[a]=line
    return old



class Book:
    """Exact fixed-width codec on the original clock. The decoder returns
    a canonical response table. It does not reconstruct raw submissions.
    """
    def __init__(self,n,m):
        if n<1 or m<2:
            raise ValueError("positive chain and roster of at least two")
        self.line=Line(n)
        self.n,self.m=n,m
        self.N=len(self.line.edges)
        self.at={x:j for j,x in enumerate(self.line.edges)}
        self.power=[(m+1)**i for i in range(n+1)]
        self.ordinary=usable_words(m,self.N,m)
        w=self.final()
        for j in range(n,0,-1):
            w=preceding(j,w,self.power)
        self.total=w[0][0]-(m+1)**self.N+self.ordinary
        self.bits=(self.total-1).bit_length()

    def final(self):
        return [[1]*(j+1) for j in range(self.n+1)]

    def layers(self,left,right,after):
        # Divide and recompute so a long-chain decoder keeps only a
        # logarithmic stack of layers, rather than the entire history.
        if left==right:
            yield after
            return
        mid=(left+right)//2
        active=after
        for j in range(right,mid,-1):
            active=preceding(j,active,self.power)
        yield from self.layers(left,mid,active)
        del active
        yield from self.layers(mid+1,right,after)

    def blocks(self,j,a,b,w):
        # Output the visible stars, new cutoffs and ordinary slot count.
        # While no star has appeared, the no-star suffix lives in its own book.
        rest=w[a][b]
        if not a:
            rest-=(self.m+1)**(self.N-j*(j+1)//2)
        yield (),a,b,j-b,rest
        for i in range(b+1,a+1):
            yield (i,),a,i,j-i,w[a][i]
        for i in range(a+1,j+1):
            yield (i,),i,a,j-a-1,w[i][a]
            for l in range(a+1,i):
                yield (i,l),i,l,j-l-1,w[i][l]

    def stars(self,table,j,a,b):
        positions=[]
        for i in range(j,0,-1):
            if i<=b:break
            if table[self.at[i-1,j]]==self.m+1:
                positions.append(i)
                a,b=max(a,i),min(a,i)
        return tuple(positions)

    def occupy(self,table,j,a,b,star,digits=None):
        """Read or write one block. Omitted cells become forced responses."""
        code=0
        for i in range(j,0,-1):
            key=self.at[i-1,j]
            if i<=b or i in star:
                if digits is not None:table[key]=self.m+1
                if i in star:a,b=max(a,i),min(a,i)
            elif digits is None:
                code=(self.m+1)*code+table[key]
            else:
                table[key]=digits.pop()
        if digits is not None:assert not digits
        return code

    def encode(self,logs):
        if len(logs)!=self.m:raise ValueError("wrong roster")
        return self.encode_table(raw_table(self.line,logs))

    def encode_table(self,table):
        if not always(self.line,self.m,table):
            return no_stars(self.m,self.N,table=table)
        rank=self.ordinary
        a=b=0
        for j,w in enumerate(self.layers(1,self.n,self.final()),1):
            star=self.stars(table,j,a,b)
            for seq,x,y,num,rest in self.blocks(j,a,b,w):
                if star==seq:
                    code=self.occupy(table,j,a,b,star)
                    assert code<self.power[num] and rest>0
                    rank+=code*rest
                    a,b=x,y
                    break
                rank+=self.power[num]*rest
            else:raise ArithmeticError("unreachable star positions")
        assert self.ordinary<=rank<self.total
        return rank

    def decode(self,rank):
        if type(rank)!=int or not 0<=rank<self.total:
            raise ValueError("invalid label")
        if rank<self.ordinary:
            return no_stars(self.m,self.N,rank=rank)
        rank-=self.ordinary
        table=[0]*self.N
        a=b=0
        for j,w in enumerate(self.layers(1,self.n,self.final()),1):
            for seq,x,y,num,rest in self.blocks(j,a,b,w):
                span=self.power[num]*rest
                if rank<span:
                    code,rank=divmod(rank,rest)
                    digits=[]
                    for _ in range(num):
                        code,v=divmod(code,self.m+1)
                        digits.append(v)
                    assert code==0
                    self.occupy(table,j,a,b,seq,digits)
                    a,b=x,y
                    break
                rank-=span
            else:raise ArithmeticError("unreachable label")
        assert rank==0
        return tuple(table)

    def reply(self,label,excluded,live,skip=0):
        if any(type(v)!=int or not 0<=v<=self.m for v in excluded):
            raise ValueError("unknown contributor")
        if skip not in (0,*self.line.bit.values()) or not 0<=live<=self.line.links:
            raise ValueError("outside policy")
        return answer(self.line,self.decode(label),excluded,live,skip)

    def merge(self,label1,label2):
        return self.encode_table(join_tables(self.m,self.decode(label1),self.decode(label2)))
