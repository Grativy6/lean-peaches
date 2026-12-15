"""An exact count from the other end of the line.

This check walks over earlier rather than later endpoints and sums over
all possible sizes of each matching pair of subsets. It deliberately uses
neither the optimized recurrence nor the closed binomial weight.
"""
from math import comb
import sys

from codec import Codebook


def forward(n):
    # Prefix at previous left endpoint i, current right endpoint j.
    # Count choices of matching subsets of a common positive size.
    ways=[[0]*(n+1) for _ in range(n+1)]
    for l in range(1,n+1):
        for r in range(1,n+1):
            ways[l][r]=sum(comb(l,s)*comb(r,s) for s in range(1,min(l,r)+1))
    prefix=[[0]*(n+2) for _ in range(n+1)]
    prefix[0]=[1]*(n+2)
    for a in range(1,n+1):
        here=prefix[a]
        for j in range(a,n+1):
            for i in range(a):
                value=prefix[i][j]
                for r,weight in enumerate(ways[a-i][1:n+2-j],1):
                    here[j+r]+=value*weight
    return sum(row[-1] for row in prefix[1:])


if __name__ == "__main__":
    links = int(sys.argv[1]) if len(sys.argv)>1 else 137
    actual = Codebook(links)
    independent = forward(links)
    if actual.count != independent:
        raise RuntimeError("The two interval counts differ")
    print(f"{links} links. Both counts give {independent} labels.")
    print(f"Minimum fixed width {actual.bits} bits, {actual.width} whole bytes.")
