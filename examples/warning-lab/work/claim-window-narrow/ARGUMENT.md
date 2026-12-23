# Why the branches stay narrow

[Guide](README.md) · [Replay and names](MAP.md) · [Interactive search](index.html)

## The question

There are $S_k(n)=\sum_{j=0}^k\binom{n}{j}$ legal reports, including no swap. Each subset identifies the exact labeled runs that swapped. With one common overflow symbol available only when $k<n$, the minimum fixed width increases precisely at

$$k<n,\qquad S_k(n)=2^b.$$

Call this a hit. Write $z(n)=v_2(S_k(n))$ for the number of trailing binary zeros. For $k>0$, the count grows strictly with $n$ by Pascal's identity. If $n$ is a hit, every earlier count is positive and smaller than $2^b$. Consequently $z(n)$ is **strictly greater** than the depth of every earlier row. A record alone need not be a hit.

## What one branch can certify

At depth $d$ let $0\le r<2^d$. The branch checks rows $r+2^d t$ for nonnegative $t$. If the first $k+1$ values have depth $a$, their counts are all congruent to $2^a$ modulo $2^{a+1}$. The count is a polynomial of degree at most $k$ along the progression. Every forward difference of order $k+1$ vanishes. Apply this recurrence to the counts minus $2^a$. Divisibility propagates without division, so the whole branch has depth $a$. Only the smallest member can still be a hit. Different depths in the initial sample prove variation immediately.

A useful trap has $k=3$, $r=7$, $d=3$.

| Sample | Row | Count | Trailing zeros | Hit |
| ---: | ---: | ---: | ---: | --- |
| 0 | 7 | 64 | 6 | yes |
| 1 | 15 | 576 | 6 | no |
| 2 | 23 | 2,048 | 11 | yes |
| 3 | 31 | 4,992 | 7 | no |

At five swaps, rows 3 and 7 both have depth 3 before row 11 reaches 10. Even a halfway hit can be lost to this shortcut.

## Why at most k branches vary

Take a disjoint family of branches, possibly at different depths. In each varying branch choose two rows $x_i,y_i$ such that $|F(x_i)|_2<|F(y_i)|_2$, where $F=S_k$. Here $|a|_2=2^{-v_2(a)}$ for nonzero integer $a$. Within a branch, the two rows agree in more low digits than either shares with any representative of another branch.

Suppose there are more than k branches. Interpolate $F$ at the $x_i$. Let $D_i=\prod_{j\ne i}|x_i-x_j|_2$. Pick $i$ maximizing $|F(x_i)|_2/D_i$. At $y_i$ all distances to other representatives are unchanged. Its distance to $x_i$ is no larger than any distance from $x_i$ to another representative. In each Lagrange term the numerator product is therefore at most $D_i$, including the terms where the omitted factor belongs to a different representative. Each term has norm at most

$$\frac{|F(x_j)|_2}{D_j} D_i\le |F(x_i)|_2.$$

The 2-adic norm of the sum is bounded by its largest term. This contradicts the choice of $y_i$. Each branch can use its own pair and its own depth threshold. The [weighted lemma](WeightedBound.lean) works over every prime.

## The search and its cost

The varying branches at depth $d$ are the only places where the band $[2^d,2^{d+1})$ could have a hit. Check the row $r+2^d$ in each of them. Its exact-power flag is already present at offset one. A varying child has a varying parent. To split a branch append the next $k+1$ samples and distribute the resulting $2(k+1)$ values by even and odd offsets. The [cache proof](Cache.lean) shows the children receive exactly their own first $k+1$ samples.

Write $w_j$ for the number of varying branches at level $j$. The exact number of readings to build level $d$ is

$$Q_d=(k+1)\left(1+\sum_{j<d}w_j\right),\qquad w_j\le\min(2^j,k).$$

Each batch is disjoint from all previous batches. This gives $Q_d\le(k+1)(2^h+k(d-h))$ for any $h\le d$. The earlier odd cutoff in Window.Block.band_bits says that every hit for odd $k\ge3$ is below $2^{2k-1}$. Taking $D=2k-2$ and $h=0$ gives $Q_D\le 2k^3-k+1$. The proof never needs to separate or enumerate the infinite roots.

All probes through depth $d$ are below $2^d(k+1)\le2^{d+k}$. Since $S_k(n)\le(n+1)^k$, every such depth is at most $k(d+k)$. The tag stores the depth in $\lceil\log_2(1+k(d+k))\rceil$ bits and a power flag in one more. The [decoder](TagSize.lean) works with this width on every requested row. A reader agreeing on these replies reconstructs the same path and list even if all its other answers change.

## Keeping every reading inside

Let $L$ be the window length in bits. Put $h=\lfloor\log_2 k\rfloor+1$, $N=2^h$ and $d=L-h$, assuming $L\ge h$. At level $d$ each branch has $N$ rows inside the window. Offset zero has already been decided. The remaining slots through $k$ are in the cache. Ask only for the power flag at offsets $k+1$ through $N-1$. Rows below the stride have already been settled. Every later hit must lie in a varying branch.

The saved addresses lie below $(k+1)2^d$. The additional flags occupy the part of the next batch below $N2^d$. Every later batch starts beyond that point. Thus the shorter reader keeps exactly the original in-window addresses. For $k=1$ there is no extra batch needed. The exact new bill is

$$Q_d+(N-k-1)w_d.$$

At 17 swaps, $L=33$, $h=5$, $d=28$, $N=32$. The first five levels have at most $1+2+4+8+16=31$ open branches in total. Each remaining level has at most 17. This gives $18(32+17\cdot23)=7,614$ ordinary replies, plus $14\cdot17=238$ flags. The observed tree attains both limits. At $k=2^m-1$ the flag bill is zero because $N=k+1$.

## Two different sharpness questions

**For these counts.** When $k=2^m$, at depths below $m$ the first two positions are in the saturated prefix $S_k(n)=2^n$. At depth $m+s$, each of the $2^m$ low endings has one lift where $2^s$ divides the count. The next step changes that count by $2^s$ modulo $2^{s+1}$. The first pair already proves variation. These lifts fill the entire width bound, so every other branch is constant. This gives exactly $\min(k,2^d)$ open branches at every depth, yet two samples determine variation. That distinction matters when pricing a particular search.

**For unknown coefficients.** Let an observer know only that the counts have the form $\sum_{j\le k}a_j\binom{n}{j}$ with positive natural coefficients, strictly increasing values above two, and $k>0$. Give it the same tags as before. It needs exactly $k+1$ samples in the worst case to decide whether depth is constant. The triangular matrix on rows 0 through k has ones on its diagonal. Equal depths there force congruence to a constant at every row.

For the lower bound, start with $1+2S_k(n)$, always odd and greater than two. Consider any k queried rows. The $2^{k+1}$ vectors of binary coefficients produce at most $2^k$ parity transcripts. Two distinct vectors agree there. Add both polynomials to the baseline. The new series stays odd on all queried rows, so even the power flags agree. Somewhere among rows 0 through k the added sum is odd, by the same triangular argument. There the new count is even. The pair remains strictly increasing. This works for any fixed list of k rows, including the list a deterministic adaptive reader would select along the all-odd transcript. Lean states the fixed-query equivalence and the collision for every such list. The adaptive consequence is a transcript argument.

## Unresolved

Neither lower bound proves that all searches for this specific known $S_k$ require cubic cost. Uniqueness of the halfway hit for every odd allowance from five up also remains a separate question.
