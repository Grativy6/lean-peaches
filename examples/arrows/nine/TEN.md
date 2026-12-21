# Can six familiar directions and four new ones do it?

[Main result](README.md) · [Opposite shifts](try_ten.py) · [All shifts in this frame](more_ten.py)

This is a separate **restricted** search for a construction. Take $p=(\sqrt5-1)/2$ and work at edge $4p$. Let $F_i$ be the six cyclic placements of $(0,1,\pm p)$. The signed cloud

$$
 B=\{\textstyle\sum_{i=1}^6 s_i F_i:s_i=\pm1\}
$$

contains the required centered cube and dodecahedron. We tested the 1,024 positions

$$
 B+2\sum_{j\in S}a_j,\qquad S\subseteq\{1,2,3,4\},\quad
 \|a_j\|^2=3-\phi .
$$

Here $F_i$ and $a_j$ are half-arrows. The six old ones vary by signs. The center is fixed to the middle of the original B cloud with the four extras all off. Reversing an extra permits any fixed on/off choice as baseline. Require the I vertices to be precisely $\pm 2F_i$. Leave O and T free to turn. **This choice of base, center and I does not work.**

## The two-shift idea

Let $H$ be any element of $B/2$. If both $H$ and $-H$ are subset sums of the extras, the twelve I vertices are immediate. With shift $H$, take the opposite B word and reverse exactly one sign to recover one tip. Use $-H$ for the other. [The exact control](try_ten.py) checks the tips, D and C and reduces the 64 choices of H to four orbits by signed Gram symmetries.

Neither shift can be a singleton by its length. A difference of length $2\|H\|$ cannot be one extra either. If two pairs intersect in a single vector $a$, both $H-a$ and $-H-a$ would have the length of $a$, forcing $H=0$. The remaining possibilities, up to relabeling and exchange, use all four vectors.

| Sets for the two shifts | Sizes of common part, first arm, second arm |
| --- | --- |
| Two disjoint pairs | 0, 2, 2 |
| A pair and triple sharing one | 1, 1, 2 |
| Two triples sharing a pair | 2, 1, 1 |
| A pair inside all four | 2, 0, 2 |

Solve the two sum equations for two vectors, leaving two actual generators $X,Y$. Use [the same rank test](PROOF.md) on lengths, O and T. For any two opposite O endpoints their sum is a relation $m+aX+bY=0$. All nontrivial such relations are proportional, since two independent ones would force $X,Y\in K^3$ and exclude O. The [program](check/try_ten.cpp) tries no relation and every normalized nontrivial relation from a pair. It substitutes the relation into the candidate positions to pair exact opposites. It also adds its three scalar equations and its dot products with $X,Y$, so the substituted equations follow from the original ones in the lift. Retain three mutually perpendicular O radii, then try to complete T with four oriented positions and their exact products.

The bounds of §7 hold using the uneliminated rows. In these four parameterizations the constant parts of the extra vectors are multiples of H with total absolute multiplier at most three and their two variable coefficients have absolute value at most one. Each rational coordinate block of a B word has magnitude at most two. A position thus has constant coefficients at most eight and motion coefficients at most eight. Even the sum of four positions lies within the stated bound. Normalizing any relation uses a nonzero coefficient of magnitude at most sixteen. Distinct actual corners of a regular solid cannot collapse to the same substituted vector modulo a retained prime, since their squared distance is nonzero there. For O and T these distances are the edge squared or twice it.

[All 24 primes](final10.log) leave 2,492 candidate O triples per prime counting intermediate choices, with no compatible T. These triples are necessary-test matches, not 2,492 actual octahedra.

## Must the shifts be opposite?

We can drop that assumption for this base and this I. The six $F_i$ are rationally independent. For a shift $Z$ that can supply any I vertex,

$$
 2Z=\pm2F_i-\sum_j s_j F_j .
$$

Its six coefficients are all $\pm1$, or one has magnitude three and the others have magnitude one. The first kind supplies six tips, one per axis. The second supplies just one. No such Z is empty or a singleton, checked by its exact norm.

Among the eleven possible nonsingleton masks of length four, usable masks have rank at most three. Four independent ones would put all extras in $K^3$. No usable mask can be the sum of two others, by parity of the six coefficients. [The mask check](check/shifts.py) tries all triples and five-element sets. Every usable triple must be independent and there can be at most four usable masks. Thus at least two shifts must be of the six-tip kind. If there are only two masks, they must be opposite and we have already tested that case.

Otherwise choose two six-tip shifts and a third of either kind. Assume no pair already covers all twelve. If the third supplies only one tip and these three together still cover just six, a fourth would have to be the exact opposite of the first. This explains the early skip in [masks.cpp](check/masks.cpp). There are 54 ordered mask triples up to relabeling the extras. Use the four orbits for the first shift, 64 choices for the second and 448 for the third.

A verified integer inverse gives each extra as $(m_j+y_jt)/(2d)$ with $t$ one remaining extra outside $K^3$. Require every fixed length and all twelve tips among the 16 shifts with vanishing free coefficient. For $L=3-\phi$, the remaining length equations are

$$
 2y_j m_j\cdot t=(4d^2-y_j^2)L-\|m_j\|^2.
$$

| Pass | Count |
| --- | ---: |
| Ordered possibilities tested after skips | 6,027,912 |
| Fixed lengths consistent | 1,297,412 |
| All twelve tips available | 34,656 |
| Inconsistent linear equations | 9,752 |
| Rank three, which forces $t$ into $K^3$ | 24,816 |
| Consistent rank two | 88 |

For the last 88, an O radius equation reduces to a linear equation in $t$ because $\|t\|^2=L$. It must lie in the augmented span of the two length equations. Otherwise it is inconsistent or forces $t$ into $K^3$. Enumerate all positions with their opposites, comparing the fixed part and free coefficient separately since $t\notin K^3$. [None](masks.log) supplies even three possible O axes.

## Unresolved

The [next study](../turn/README.md) permits any orientation of the icosahedron and still rules out ten in this frame. A design with a different starting frame remains possible.
