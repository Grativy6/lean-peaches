"""Rank the additional information when each turn has at most one supplier.
Names and links start at zero. Integers mark sets by bits, MANY means overflow.
"""
from pathlib import Path
import sys
from paths import weights

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"two-departures"))
from refresh import project, raw, answer, MANY


def table(n, m, records):
    """Apply the single-supplier rule to exact turns, before taking unions."""
    turns = {}
    for i,j,who in records:
        if turns.setdefault((i,j),who) != who:
            raise ValueError("two names on one turn")
    return raw(n,m,[(i,j,who) for (i,j),who in turns.items()])


def smallest_name(mask):
    return mask & -mask


class Update:
    """Use a shared original one-withdrawal report and a known departure mask.
    A sender retains the exact table. The decoder returns the residual summary
    with allowance 2 - number of known departures. Labels are zero-based.
    """
    def __init__(self, before, roster, gone=0):
        if roster<3 or not 0<=gone<(1<<roster) or gone.bit_count()>2:
            raise ValueError("need at least three names and at most two already lost")
        if any(len(row)!=j+1 or row[-1]==MANY for j,row in enumerate(before)):
            raise ValueError("one supplier per turn required")
        self.old, self.roster, self.gone = before, roster, gone
        self.finished = gone.bit_count()==2
        self.z = list(range(1,len(before))) if self.finished else [
            row.count(MANY) for row in before[1:]]
        self.colors = 1 if self.finished else roster-1
        self.w = weights(self.z, self.colors, force=not self.finished)
        self.size = self.w[0][0]
        self.bits = (self.size-1).bit_length()

    def base(self, j, end):
        # Children of the minimal old star. Their exact names are known.
        b = self.old[j-1][end-1] | self.old[j][end]
        if b==MANY or b.bit_count() not in (1,2):
            raise ValueError("unreachable old report")
        return b

    def color(self, j, end, true):
        b = self.base(j,end)
        if b.bit_count()==2:
            return int(true!=b)
        second = true & ~b
        if second.bit_count()!=1:
            raise ValueError("a shortest backup needs a single new name")
        return second.bit_length()-1-int(second>b)

    def names(self, j, end, color):
        b = self.base(j,end)
        if b.bit_count()==2:
            if color>1:
                raise ValueError("unused color")
            return b if color==0 else MANY
        return b | (1<<(color+int((1<<color)>=b)))

    def encode(self, support):
        if project(support,1)!=self.old:
            raise ValueError("wrong initial summary")
        rank, low = 0, 0
        for j, end in enumerate(self.z,1):
            prev = self.z[j-2] if j>1 else 0
            cells = support[j][:end]
            if self.finished:
                t = sum(bool(x & ~self.gone) for x in cells)
            else:
                t = sum(x.bit_count()>2 for x in cells)
                if end>prev and t==end:
                    t-=1  # mark an isolated shortest overflow, using color 1
            rank += self.w[j-1][low]-self.w[j-1][t]
            if not self.finished and prev<=t<end:
                rank += self.color(j,end,cells[-1])*self.w[j][t]
            low = t
        return rank

    def decode(self, label):
        if not 0<=label<self.size:
            raise ValueError("out of range")
        result = [self.old[0]]
        low = 0
        for j, end in enumerate(self.z,1):
            prev = self.z[j-2] if j>1 else 0
            row = self.w[j-1]
            t = low
            while t < end and label >= row[t]-row[t+1]:
                label -= row[t]-row[t+1]
                t+=1
            if self.finished:
                cells = (MANY,)*t + (0,)*(end-t)
            else:
                pair = 0
                if t<prev:
                    pair = result[j-1][t]
                    if pair==MANY:
                        raise ValueError("unused continuation")
                elif t<end:
                    color,label = divmod(label,self.w[j][t])
                    pair = self.names(j,end,color)
                    if pair==MANY and end!=t+1:
                        raise ValueError("overflow must be isolated")
                cells = (MANY,)*t + (pair,)*(end-t)
            result.append(cells+self.old[j][end:])
            low=t
        assert label==0
        return project(result,2-self.gone.bit_count(),self.gone)


def old_shape(z, first=0):
    """Shared one-departure table used by the extremal construction."""
    return ((1<<first,),)+tuple((MANY,)*end+(1<<first,)*(j+1-end)
                                for j,end in enumerate(z,1))


def realize(z, roster, label, first=0):
    """Construct a genuine single-supplier log for each abstract marked shape."""
    report=old_shape(z,first)
    target=Update(report,roster).decode(label)
    exact=[[0]*(j+1) for j in range(len(report))]
    triples=[]
    for j,row in enumerate(target):
        for i in range(j,-1,-1):
            children=0 if i==j else exact[j-1][i] | exact[j][i+1]
            if row[i]==MANY:
                fresh=0 if children.bit_count()>=3 else smallest_name(((1<<roster)-1)&~children)
            else:
                fresh=row[i]&~children
            if fresh:
                assert fresh.bit_count()==1
                triples.append((i,j,fresh.bit_length()-1))
            exact[j][i]=children|fresh
    support=table(len(report),roster,triples)
    assert project(support,2)==target and project(support,1)==report
    return triples
