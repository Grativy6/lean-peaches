"""Check the construction on actual blocks. Search small cases without assuming a formula."""
from itertools import product

def partitions(n, groups=0, prefix=()):
    if not n:
        yield prefix
    else:
        for v in range(groups+1):
            yield from partitions(n-1,max(groups,v+1),prefix+(v,))

def test(n,r):
    # Each voter can lead. Derive the block directly by seating followers.
    blocks=[tuple((j+d)%n for d in range(1,r)) for j in range(n)]
    seatings=[(i,j) for i,j in product(range(n), repeat=2) if i not in blocks[j]]
    q=n//(n+1-r)
    labels=[(q*i%n)//q for i in range(n)]
    target=(n+q-1)//q
    assert len(set(labels))==target
    assert all((labels[i]==labels[j])==(i==j) for i,j in seatings)
    if n<=8:
        # Give the other reviewer unlimited labels. Test all partitions of this
        # reviewer's inputs up to relabeling. A conflict defeats any decision rule.
        for side in [0,1]:
            least=n
            for code in partitions(n):
                m=max(code)+1
                if m>=least:
                    continue
                notes={}
                for i,j in seatings:
                    pair=(code[i], j) if side==0 else (i,code[j])
                    if notes.setdefault(pair,i==j)!=(i==j):
                        break
                else:
                    least=m
            assert least==target,(side,least,target)
    return len(seatings)

if __name__=='__main__':
    sizes=[test(n,r) for n in range(2,65) for r in range(2,n+1)]
    print(f'Checked {len(sizes):,} rings and panel sizes, {sum(sizes):,} admissible seatings.')
    print('Independent search through eight names found the same minimum on each side.')
