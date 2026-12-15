# Three people on 137 links

[Question](README.md) · [Counting rule](count.md) · [Token search](three.py) · [Independent search](independent.py)

This is a finite calculation with a proof of the exclusions. There are $d=136$ positions on the shortened line, $c=2$ possible companion names for Alice and 272 letters per word. The [full-shape theorem](many.md) does not extend to two colors.

## Result

The maximizing old shapes have as their shortest ambiguous intervals
$$
 [1,2],\ [2,3],\ [4,5],\ [6,7],\ \ldots,\ [136,137]
$$
or the reflected arrangement. The first has upper cutoffs $1,2,2,4,4,\ldots,134,134,136$. Its word is $UDUD(DUUD)^{67}$.

The exact maximum count requires **271 bits**. Putting backups on every adjacent pair gives only ${272\choose136}$ reports, which would fit in 268 bits. The [construction](exclusive.py) supplies genuine single-supplier logs for the winning shape. The same maximum applies after Alice is known to be the first departure. Both departing names known instead costs 263 bits.

## A bound for every unexamined middle

Use the [gap matrices](count.md) on heights 0 through 136. A complete walk cannot rise higher because it has only 136 upper up steps. Let $R=40397/10000$. The three bounds are
$$
 \|UP\|^2\le R,\qquad
 \|U^2P\|^2\le R^2,\qquad
 \|U^3\|^2\le R^3.
$$
The first follows from the positive test vector $(1,\sqrt2,\sqrt2,\ldots)$ for $UPD$, with eigenvalue 4 before truncation.

For the last two, use the binomial row calculation in [the run bound](many.md) with $c=2$ and truncate the sums after index 136. The truncated sums are upper bounds since multiplying the finite bands omits only nonnegative terms. For each matrix [three.py](three.py) searches for a positive integer vector and directly checks every one of the 137 inequalities, using cross multiplication. The choice of starting vector and the iteration are unnecessary for trusting the final inequalities once checked.

Group a rising run into plain triples followed by a terminal block of one, two or three U letters and $P$. Pair it with a falling run that starts with $P$ and one, two or three D letters followed by plain triples. This uses $P^2=P$. Every block has squared norm at most $R$ to the power of its length. Reversal with U and D interchanged gives the transpose and the same block boundaries. Initial D letters and final U letters cost nothing next to $e$ and $e^\top$, respectively.

## Cut at both ends

For a legal block prefix $X$ of length $b$, compute
$$
 q(X)=\|eX\|^2/R^b.
$$
After any whole block this quantity cannot increase. The search stores a row $(x_0,\sqrt2 x_1,\sqrt2 x_2,\ldots)$ by its integer coordinates $x_i$ and compares $q$ to rational thresholds exactly. For disjoint prefix and reversed suffix cuts $X,Y$, the full count is at most
$$
 R^{136}\sqrt{q(X)q(Y)}.
$$
All unexamined blocks between them were covered by the norm bound.

The first search branches on each legal next block, rejecting any prefix whose height exceeds one. At the start, two leading D letters already give $q=R^{-2}$, below both cutoffs. Any further leading D letters leave the initial row unchanged. Thus only zero and one leading D require deeper exploration. Before the final run of unmatched U letters, all 136 D letters must already have occurred.

1. Cut when $q\le118/1000$, or at the first boundary at or beyond 134 letters. Each block is at most three letters long, so the cut is no later than 136. Every branch reached the norm cutoff by length 118.
2. Repeat with $114/1000$. A word cut by this stricter bound on either end cannot tie the displayed example. The first search supplies the opposite bound and the resulting product is strictly smaller than the square of the example’s count. The script tests that inequality with integers.
3. There are only two surviving boundary strings. For every ordered pair, fill the remaining zero to four letters in all ways. Keep only balanced, admissible words. Extra candidates across a cut are harmless because complete words are reevaluated from the start.

Five complete words remain for evaluation. The suffix counts and direct weighted walks agree. Only the example and its mirror attain the maximum.

## Independent control

[independent.py](independent.py) uses $R=403961/100000$ and the different thresholds $237/2000$ and $57/500$. For each run length $p=1,2,3$, it checks positive rational elimination pivots of
$$
 R^p H-THT^\top,\qquad H=\operatorname{diag}(1,2,2,\ldots)
$$
where $T$ is the finite upper band with entries ${p\choose j-i}$, zeroing the first column for $p<3$. The actual block is $H^{-1/2}TH^{1/2}$. Congruence by $H^{-1/2}$ gives the required norm bound.

This search extends whole runs by single letters. It can stop a residue class of run lengths when the **unprojected** norm drops under the cutoff, because three further equal letters cannot increase the normalized norm. It applies the projection before the descent. It retains unprojected rising prefixes at the middle boundary to allow longer runs. Within the middle window there is a boundary for every residue modulo three. It directly sums counts forwards through the rows for each complete candidate.

The second calculation examines 25 full candidates. It gives the same integer and precisely the same two maximizing words. These calculations bound the stated length. They do not extrapolate a pattern to all lengths.
