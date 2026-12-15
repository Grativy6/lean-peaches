"""Return paths on a chain, with named turns and separately controlled links.
Tick i is 2**i-1 before an increasing affine correction. A turn (i,j)
returns from j to i. Examples use reference bounds at the actual times.
"""
from itertools import combinations
from fractions import Fraction


class Line:
    def __init__(self,n):
        if n<1: raise ValueError("at least one pressure link")
        self.n=n
        self.edges=[(i,j) for i in range(n) for j in range(i+1,n+1)]
        self.bit={p:1<<h for h,p in enumerate(self.edges)}
        self.names=(1<<len(self.edges))-1
        self.links=(1<<n)-1
        self.required=[(1<<j)-(1<<i) for i,j in self.edges]
        self.shifts={2**j-2**(i+1):(i,j) for i,j in self.edges if j>i+1}

    def reach(self,log):
        """All pairs connected by at least one surviving return chain."""
        seen=[1<<j for j in range(self.n+1)]
        for (i,j),flag in self.bit.items():
            if flag&log:
                seen[j] |= seen[i]
        return sum(flag for (i,j),flag in self.bit.items() if seen[j]>>i&1)

    def essential(self,log,k=1):
        """Keep just the turns that can be a cover after at most k deletions."""
        if log<0 or log>self.names or k<0: raise ValueError("invalid log or allowance")
        keep=0
        for pair,e in self.bit.items():
            if not log&e:continue
            i,j=pair
            inside=[b for (x,y),b in self.bit.items() if b!=e and b&log and i<=x<y<=j]
            # Any successful deletion can be padded to min(k,len(inside)).
            if any(not self.reach((log^e)&~sum(group))&e
                   for group in combinations(inside,min(k,len(inside)))):
                keep |= e
        return keep

    def accepts(self,log,up,ignored=0,rate=1,offset=0):
        """Exact rational clock. Return the pressure-cycle verdict.
        All values are limits recomputed for the corrected marks.
        """
        if rate<=0 or offset<0: raise ValueError("clock must increase from nonnegative time")
        actual=log&~ignored
        correction=(1+Fraction(offset))/Fraction(rate)-1
        if correction==0:
            return bool(actual & self.fitting(up))
        pair=self.shifts.get(correction)
        return bool(pair and (up>>pair[0]&1) and self.reach(actual)&self.bit[pair])

    def fitting(self,up):
        return sum(1<<i for i,needed in enumerate(self.required) if up&needed==needed)

    def cuts(self,i,j):
        """All tests required for a return from j to i. i on the low side."""
        if (i,j) not in self.bit:raise ValueError("bad endpoints")
        for middle in range(1<<(j-i-1)):
            left=(1<<i)|(middle<<(i+1))
            yield sum(e for (x,y),e in self.bit.items() if
                      i<=x<y<=j and left>>x&1 and not left>>y&1)


def tags(m):
    """Rosters surviving exactly one withdrawal, with at least two names."""
    if m<2: raise ValueError("requires two names")
    full=(1<<m)-1
    return [full^(1<<i) for i in range(m)]


def union(items):
    result=0
    for x in items: result|=x
    return result


def pooled(rows,eligible):
    return union(x for i,x in enumerate(rows) if eligible>>i&1)


def pack(rows):
    """Which complete surviving pools must be saved to handle these rosters?"""
    groups=set(rows)
    return sorted(R for R in groups if R!=union(T for T in groups if T!=R and T&R==T))


def extend(line,views,eligible,add=0):
    """Combine decoded return-path summaries. Refuse a roster not covered.
    An uncovered roster may still be decidable on one particular record.
    """
    suitable=[T for T in views if T&eligible==T]
    if union(suitable)!=eligible:
        raise ValueError("not enough source views")
    return line.essential(add|union(views[T] for T in suitable))


class OldReport:
    """Read the actual four-link contributor label via Labels.decode.
    rows[i] is the old reduced list after removing source i. All original
    lists must have been nonempty, as on Work's combined-policy board.
    """
    def __init__(self,line,rows):
        self.line=line
        self.rows=tuple(rows)
        self.m=len(rows)
        self.eligible=tags(self.m)
        self.stride=len(line.edges)
        self.yes={self.atom(1<<i,line.names) for i in range(self.m)}
        self.possible=(1<<(self.m*self.stride))-1
        for up in range(1<<line.n):
            fitting=line.fitting(up)
            for ignored in (0,*line.bit.values()):
                test=fitting&~ignored
                for visible,owners in zip(rows,self.eligible):
                    atoms=self.atom(owners,test)
                    if visible&test:
                        self.yes.add(atoms)
                    else:
                        self.possible &= ~atoms
        if not self.valid(self.possible):raise ValueError("inconsistent report")

    def atom(self,owners,mask):
        return sum(mask<<(i*self.stride) for i in range(self.m) if owners>>i&1)

    def valid(self,log):
        return log&~self.possible==0 and all(log&test for test in self.yes)

    def decode(self,log):
        return tuple(log>>(i*self.stride)&self.line.names for i in range(self.m))

    def outcomes(self,eligible,up,ignored=0,rate=1,offset=0,add=0):
        """Map every possible answer to an illustrative compatible input.
        add is a known pooled list of eligible additions. A missing answer
        cannot be achieved by any compatible input under this model.
        """
        line=self.line
        def test(rep):
            data=pooled(self.decode(rep),eligible)|add
            return line.accepts(data,up,ignored,rate,offset)
        if not test(self.possible):return {False:self.decode(self.possible)}
        result={True:self.decode(self.possible)}
        correction=(1+Fraction(offset))/Fraction(rate)-1
        cuts=[line.fitting(up)] if correction==0 else line.cuts(*line.shifts[correction])
        for cut in cuts:
            target=cut&~ignored
            if add&target:continue
            smaller=self.possible & ~self.atom(eligible,target)
            if self.valid(smaller):
                assert not test(smaller)
                result[False]=self.decode(smaller)
                break
        return result
