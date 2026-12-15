# The finite part and the two end patterns

[Human result](README.md) · [Norm estimates](root.md) · [Uniform conclusion](end.md)

## The representation

Take $d=n-1$. From the [support reduction](../single-supplier/count.md), every old report has an upper shape $0\le z_1\le\cdots\le z_d$, with $z_j\le j$. For this shape the greatest number of possible updates is
$$
 V(z)=\sum_t 2^{\#\{j:z_{j-1}\le t_j<z_j\}}.
$$
Here $z_0=t_0=0$, $t_{j-1}\le t_j\le z_j$ and $t_j<z_j$ whenever $z_{j-1}<z_j$. Alice supplying the singletons realizes the upper bound, including after her specified departure. The earlier argument proves this both for old reports whose shortest ambiguous stretches are adjacent pairs and for those with longer shortest stretches.

Encode $z$ by a word of $d$ letters U and $d$ letters D, with exactly $z_j$ U letters before the $j$-th D. Every prefix has height $\#U-\#D\le1$. In the [gap walk](../single-supplier/count.md), $U$ has diagonal one and upper diagonal $\sqrt2,1,1,\ldots$, $D=U^\top$, $P$ sets coordinate zero to zero and $e=(1,0,\ldots)$. Insert $P$ at every adjacent UD. The scalar from $e$ back to $e^\top$ counts $V$. No symbol is inserted at DU.

The important words are the full $(UD)^d$ and
$$
 C(p,q,k)=(UD)^p\,D\,(UUDD)^k\,U\,(UD)^q,\qquad
 d=p+q+1+2k .
$$
The latter backs $p$ consecutive pairs, skips one pair, repeats “back one, skip one” $k$ times and backs the last $q$ pairs. A reversed word with U and D exchanged has the same scalar and interchanges $p,q$.

## How to discard branches without losing a tie

Use the real $R$ in [the norm proof](root.md) and write $L=4.03960177<R<H=4.03960178$. A block of length $j$ is normalized by division by $R^{j/2}$. Factor each complete peak by
$$
 U^a P D^b=(U^a P)(P D^b).
$$
Split off plain triples from the left on the rising side and the right on the falling side, leaving projected blocks of length one through three. Each normalized block is a contraction. This subdivision agrees under reversal and transpose. Unmatched initial D letters and final U letters cost nothing next to $e$ and $e^\top$.

For a prefix matrix $X$ at such a boundary with length $l$, put
$$
 Q(X)=\|eX\|^2/R^l .
$$
This cannot increase as more whole blocks arrive. At disjoint cuts from the left and the reflected right, with prefixes $X,Y$, Cauchy gives
$$
 \text{score}^2/R^{2d}\le Q(X)Q(Y).
$$
The implementation stores $(x_0,\sqrt2 x_1,\ldots)$ as integers $x_i$. It rounds an upper bound for $Q$ upwards using $L^l$, and rounds a trial word’s squared normalized score downwards using $H^{2d}$. Comparisons use integer arithmetic throughout.

## Up to 524 links

[finite.py](finite.py) checks $0\le d\le523$. It exhausts all shapes for $d\le6$. Otherwise a cut can be taken at a block boundary from $d-2$ through $d$ letters from each end. There are at least $d$ letters before the terminal unmatched U run, and no block is longer than three.

The search starts with zero or one initial D. Two already give $Q\le1/L^2<0.113$. The search considers all lengths of a rising run subject to the height bound, and all lengths of a falling run by the triple subdivision. It stops a branch if its upper bound is at most 0.113.

For each $d$ let $M_d$ be the largest saved upper bound in its three-length cut window. A feasible trial is the best of the full word and the words $C(p,q,k)$ with $p,q\le3$ of the right length. The program checks that its lower bound on squared normalized score strictly exceeds $0.113 M_d$, with $M_d>0.113$. Thus no discarded branch can tie even if paired with the best opposite end. Among the remaining cuts it keeps every pair whose product could tie, fills all zero to four intervening letters and checks the completed words directly. Invalid joins can only introduce extra trials. They cannot exclude any valid word.

The first calculation gives the following complete list. The entry $p/q$ denotes $C(p,q,k)$ with $k$ determined by the length.

| $d$ | Winners |
|---|---|
| 0 through 5 | Full |
| 6 | Full, 2/3 and 3/2 |
| Odd 7 through 523 | 2/2 |
| 8, 10, 12 | 2/3 and 3/2 |
| Even 14 through 522 | 1/2 and 2/1 |

[control.py](control.py) independently uses whole runs, a different root enclosure and plain fourth powers. Its positive vector check gives $\|U^4\|^2\le264<R^4$ by the same method as [the triple estimate](root.md). It handles run lengths modulo four. A sufficiently small unprojected vector at a given length also excludes longer lengths in that residue class by appending pure fourth powers. It allows a cut before the peak projection when a rise continues in complete blocks. This leaves up to six inner letters. Every trial is counted by forward integer sums over $t$, with no import from the first search. The second result agrees on the exact maximum and every tie at every tested length, checked against the displayed rule.

## A uniform prefix dichotomy

For $d\ge524$, use the same block language, ignoring the final length. Stop on an upper bound $Q\le0.1135$ or at either of the following valley boundaries, where a descent block has just ended:
$$
 E_i=(UD)^i D (UUDD)^{129},\qquad i\in\{1,2\}.
$$
The exhaustion crosses 22,520 nodes. Every branch stops by 523 letters. The squared normalized norms at $E_1,E_2$ are bounded above by 0.113837 and 0.116102 respectively. The search checks these values from the integer coordinates. This is a bound on **all** longer words because every valid longer word starts with a path in this finite tree before reaching its terminal unmatched U letters.

The cut from the other side obeys the same bound and is disjoint. What can still happen between the two surviving ends requires [the separate estimate](end.md). The finite search alone does not settle it.
