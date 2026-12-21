# The eleven-arrow search

[Construction at twelve](README.md) · [Integer bounds](BOUNDS.md) · [Replay](MAP.md)

## Claim and scope

Take the cyclic placements of $(0,1,\pm p)$ as six fixed directions where $\phi=(1+\sqrt5)/2$ and $p=\phi-1$. Set the initial arrow length $\rho=\sqrt{1+p^2}$, the common edge $2p$, and the center halfway along the sum of the initial six arrows. The centered positions of the original six are the 64 half-sign combinations H. Allow every subset of five more arrows of length $\rho$. Even if we also allow the empty group, **none of the 32 patterns supplies both the regular octahedron and the regular tetrahedron**. This is a computer-assisted exclusion.

The [previous reduction](../hinge/PROOF.md) shows why any eleven-arrow solution in this frame must admit two extra groups whose sums are $h$ and $-h$ for some $h\in H$. The [length argument](../hinge/REMAINDER.md) gives the [32 rows](../hinge/remaining.csv). We start from that table. The new computation does not need the previous restrictions on how many groups can supply the octahedron or tetrahedron. The two solids are free to turn independently and their groups can overlap arbitrarily.

The twelve-arrow example scales this entire setup by $\phi$. It uses the same first six lines up to reversal and the same center rule. A smaller example with the fixed six could be padded to eleven by adding unused equal arrows without changing the center. Hence, with the previous reduction, the fixed-frame minimum is twelve. An arbitrary eleven-arrow design need not admit this starting frame.

## Turning two group sums into four angles

Let $i,j,k,l$ count arrows used only in the positive group, only in the negative group, in both, or in neither. If the sum of the shared block is Z, the positive-only and negative-only blocks must sum to $h-Z$ and $-h-Z$. Any unused member of the other block of size l is still available to form the solids. In every row $l\le1$. Write $m=\|h\|$ and $L=\rho^2$.

Here are the elementary operations that parametrize each row.

* A free singleton X moves on a sphere of radius $\rho$.
* A pair of sum W is $W/2\pm V$ with $V\perp W$ and $\|V\|^2=L-\|W\|^2/4$. This follows by adding and subtracting the two squared lengths. Since the pair is interchangeable, half a turn suffices.
* A triple of sum W is X followed by a pair of sum $W-X$. Take X to be a member with the **smallest** projection on W. Write $s=\|W\|$, take its direction as the local positive pole, and call the height of X in those coordinates z. Then
$$
 \max(-\rho,(s^2-3L)/(2s))\le z\le s/3 .
$$
  The lower bound is the pair length test. For the upper bound one of three projections is no larger than their average. If $r=\sqrt{L-z^2}$, $d=\|W-X\|$ and $b=\sqrt{L-d^2/4}$, the lower height of the remaining pair is $(s-z)/2-br\sin\psi/d$ in the coordinates below. Therefore we may reject an entire range if $s-3z<2br\sin\psi/d$ throughout. Ties are allowed.

All angles below are closed intervals, so endpoints shared by two parameter boxes cause no loss. Undefined longitudes at a pole simply give redundant descriptions. All pair normals used as divisors have strictly positive lower bounds checked during chart generation. At a zero split radius the two arrows coincide and the angle is redundant.

### The five parametrizations

The numbers are row numbers in the earlier CSV starting at 1. Every arrow remains available to every point. Pair and triple order can be changed within the same membership block.

| Rows | Program name | Five arrows and degrees of freedom |
| --- | --- | --- |
| 1–2, 21–24 | `PairedFree` | Pair of sum h, pair of sum $-2h$ for $i=0$ or $-h$ otherwise, and a free X. Two circle angles and two sphere angles. |
| 3–7, 29–32 | `PairTriple` | For $k=3$ the pair sums to $-2h$ and the triple to h. Otherwise the pair sums to h and the triple to $-2h$ for $i=0$, $-h$ for $i=2$. One circle angle plus three triple angles. |
| 8–9, 12–13 | `SharedFree` | One shared-block angle, a pair angle and a free X. See below. |
| 10–11, 17–20 | `SharedTriple` | The same shared-block angle and a triple. |
| 14–16, 25–28 | `TwoPairs` | One singleton X on a restricted sphere and two pairs with their own angles. |

**Shared cases.** For $j=1$ both exclusive blocks are singletons. Take $Z=A$ perpendicular to h with $\|A\|^2=L-m^2$. The singletons are $h-A,-h-A$. Split A among the two or three shared members. For $j>1$ there is just one shared member $Z=h/2+A$, where $A\perp h$ and $\|A\|^2=L-m^2/4$. The positive singleton is $h/2-A$ and the remaining pair or triple has sum $-3h/2-A$. If $l=1$, append the free X.

**Two variable pairs.** For $i=1$, X is positive-only. The sums of the pairs are $h-X$ and $X-2h$. For $i=2$, X is shared. The pair sums are $h-X$ and $-h-X$. The height z of X along h is between $-\rho$ and $\rho$ and obeys the following restrictions from the squared pair lengths.
$$
 z\ge\frac{m^2-3L}{2m},\qquad
 \begin{cases}
 z\ge(4m^2-3L)/(4m), & i=1,\\
 z\le(3L-m^2)/(2m), & i=2 .
 \end{cases}
$$

This accounts for all five arrows of each row. Each description has **four angular variables**. We use an interval, not a mesh of fixed sample directions, for every variable.

### Coordinates, polar endpoints and symmetry

The [input check](basis.py) uses only integer arithmetic in $1,\phi$ to verify the four H orbits and reflection planes through h. For each representative there are $n=3$ or 5 planes. Their normals are short differences of initial signed tips perpendicular to h. The check verifies the reflection on all 64 H points. In particular the normal defining the local y axis has two neighbors at acute angle $\pi/n$. The z axis is h normalized and the x axis is y cross z. Two reflections give a rotation by $2\pi/n$. Thus a directed reference vector in the transverse plane may be restricted to azimuth $[0,\pi/n]$. If the reference selects the difference of an unordered pair, reversal adds a turn by $\pi$, so for odd n the sector is $[0,\pi/(2n)]$. Reflections preserve the problem since the other directions remain free.

For `PairedFree` and `PairTriple` the reference is the first interchangeable pair. For `SharedFree` and `SharedTriple` use the transverse part A of Z. For `TwoPairs` use the longitude of X. The other longitudes cover $[0,2\pi]$. Split angles of unordered pairs cover $[0,\pi]$.

For any interval $[z_0,z_1]$ of allowed heights, write
$$
 z=z_0+(z_1-z_0)(1-\cos\theta)/2,\qquad 0\le\theta\le\pi.
$$
Use the local radial and tangent directions $E=(\cos\lambda,\sin\lambda,0)$, $F=(-\sin\lambda,\cos\lambda,0)$ and pole N. Then $X=rE+zN$ with $r=\sqrt{L-z^2}$. To split a vector $W=sN+cX$ where $c=0,1,-1$, use the unit vector
$$
 J=\frac{(s+cz)E-crN}{\|W\|},\qquad V=b(\cos\psi\, F+\sin\psi\,J).
$$
F and J are perpendicular and both perpendicular to W. This gives all unordered splits. For a fixed pole a fixed transverse basis suffices. In the two shared cases the axis of the split block rotates with A. We first construct in its own pole frame, tilt that frame by the fixed polar angle, then rotate it by A's azimuth. A free singleton is independent of this tilt. The program stores the five arrows as linear combinations of $h,A,X,Y$ with Y the final split vector. In `TwoPairs` A denotes the first split instead.

## What can reject an entire box?

Each angular box gives closed balls covering every candidate sum. The [integer error calculation](BOUNDS.md) is part of the proof. For two points the program forms a bound for their sum or difference **before** taking absolute values of the resulting scalar coefficients. A shared moving component can then cancel. The triangle inequality gives the permitted distance range. All comparisons are inclusive.

Purely constant extra groups in the tables give integer multiples of h, checked by the code. They cannot supply a corner of either solid. To see why, use the mean-squared norm in the [earlier proof](../hinge/PROOF.md#coordinates). A point of H plus an integer multiple of h has all six F coordinates either integral or half-odd integral. The sum of their squares is integral or half-integral, excluding the tetrahedron's $3/4$. For the octahedron that sum would have to be 1, forcing one signed unit coefficient, but then the ordinary squared length is $L\ne2p^2$.

1. Drop a position only when its radius ball misses the required radius. The tetrahedron needs squared radius $3p^2/2$, the octahedron $2p^2$.
2. For two tetrahedron vertices x and y, $\|x-y\|=2p$ and $\|x+y\|=\sqrt2p$. A graph joins any pair which could pass both tests. Four mutually joined positions are necessary.
3. Each octahedron point needs an available opposite. For a triple of mutually perpendicular radii, $\|x+y\|=\|x-y\|=2p$ for every pair. Require three mutually joined axes. The sum identities are also checked in [Angles.lean](Angles.lean).
4. If a list is too large for a graph test the program keeps that box for subdivision. The test is only a necessary condition. A possible match never certifies an actual solid.

In [ranges.cpp](ranges.cpp), identical formal shifts are combined. When opposite shifts are both present, H is centrally symmetric so one list of points up to sign suffices. A regular tetrahedron cannot use both ends of a single line. For its pair test the program permits either relative sign if one of the two entries is reversible. It even permits inconsistent choices on different edges, which can only enlarge the list. For an octahedron either representative of a reversible line works in the perpendicular test. The code looks for an opposite for every other entry. No conditions are imposed across the two solids except that both must remain possible in the same box.

In [direct.cpp](direct.cpp) every nonconstant group is retained separately, including opposite choices. The program uses a separate recursive graph search and a different order of bisection. It requires at least six positions with possible opposites and a perpendicular triple among them. It shares the chart definitions, movement bounds and initial data with the first program.

## Coverage and outcome

Both computations start with eight intervals on each of four angles, giving 4,096 root boxes per row. Each visited box is rejected, divided into **both** closed halves on one coordinate, or reported unresolved at the depth limit. A child inherits only the radius possibilities of its parent. A radius already impossible on the parent remains impossible on the child. The scheduling weight affects efficiency only. All decisions that remove possibilities use integer bounds.

| Check | Boxes visited | Ordering rejections | Tetrahedron rejections | Octahedron rejections | Unresolved |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Opposite signs combined](ranges.log) | 1,277,916,434 | 1,750,164 | 586,589,728 | 50,683,861 | 0 |
| [Every group separately](direct.log) | 1,190,954,870 | 1,826,874 | 521,133,239 | 72,582,858 | 0 |

The visited counts include internal nodes. The rejection counts describe terminal boxes. For each row the replay verifies that visited nodes equal twice the number of terminal boxes minus 4,096. The greatest total depth was 39, counting the twelve initial splits. The limit is fourteen splits per coordinate. No conclusion was obtained by declaring small boxes empty. Every terminal box failed a necessary condition.

**Conclusion.** No member of the 32 continuous families can supply both missing solids. With the previous reduction this rules out eleven in the specified frame. [Twelve](README.md) is attained there. This proof does not enumerate arbitrary choices of the first six arrows.
