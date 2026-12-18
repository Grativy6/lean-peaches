# The seventh arrow

[Play the experiment](index.html) · [Proof and replay map](../MAP.md) · [The original twelve](https://github.com/Grativy6/lean-peaches/tree/81a29e8c8c062880c5d011b19516acba5fa3da5a/examples/solids)

18 December 2026 · Christopher Pang with Hearthline Codex · [All four studies](../README.md)

**Seven is the minimum if we may redesign the arrows. If we must keep the published directions and can only remove chairs, we need all twelve.**

## The rules

Each chair gets one fixed vector in real three-dimensional space. For a group of people saying No, add the arrows of its members exactly once. The sums available are

$$
P = \left\{\sum_{i=1}^n b_i v_i : b_i\in\{0,1\}\right\}.
$$

We ask that P contain the vertices of a regular tetrahedron, cube, octahedron, icosahedron and dodecahedron. Each vertex must be a sum of a **nonempty** group. Different solids may reuse vertices. Extra points are allowed, and the solids need not be the convex hull of *all* the sums. The arrows can have different lengths. No input vote gets a new weight depending on which shape we are looking at.

The construction has a common center, one coordinate system and no postprocessing of the sums. The lower bound even allows separate centers, scales and orientations and the empty group. The minimum is therefore seven either way. The old labels and precise old dimensions are not constraints on a redesign.

## The short version

Six arrows already make four of the solids. Replace one arrow by two arrows whose sum equals the old one. For the original four shapes use **both or neither**. For the six corners of the octahedron use **exactly one**.

In the other direction, a dodecahedron needs at least six rationally independent directions. With exactly six, the positions of its twenty vertices force each choice of a seat to have a particularly rigid pattern. Those patterns leave no way to make the three equal, perpendicular axes of an octahedron. We prove the reduction below, then check the resulting finite problem with integer arithmetic.

## Seven suffice

Write $\phi=(1+\sqrt5)/2$, $p=\phi-1$ and $q=\phi$. Then $pq=1$ and $p^2+q^2=3$. First take six arrows.

| Arrow | Vector |
| --- | --- |
| H | $(0,1,\phi)$ |
| B | $(0,1,-\phi)$ |
| C | $(\phi,0,1)$ |
| D | $(-\phi,0,1)$ |
| E | $(1,\phi,0)$ |
| F | $(1,-\phi,0)$ |

Their sum is $(2,2,2)$. All complementary group pairs have midpoint $M=(1,1,1)$. In the following calculations we subtract M to describe the shapes. The actual group sums stay where they are.

### Four shapes with six arrows

In coordinates relative to M, every choice of a group is half a signed sum of the six arrows. Inspect the pair H and B. Their signed half-sum is either $(0,\pm1,0)$ or $(0,0,\pm\phi)$. The other two pairs rotate this choice cyclically.

- Choosing the long direction in each pair gives all eight cube corners $(\pm\phi,\pm\phi,\pm\phi)$. The four with positive coordinate product form a regular tetrahedron.
- For a point with one zero coordinate, two pairs can contribute along one axis. Aligning their signs gives magnitude $1+\phi=\phi^2$. The remaining pair supplies either a short or a long coordinate.
- This produces the 12 cyclic rotations of $(0,\pm\phi,\pm\phi^2)$, the standard icosahedron scaled by $\phi$. The 12 cyclic rotations of $(0,\pm\phi^2,\pm1)$ together with the eight cube corners form the standard dodecahedron scaled by $\phi$. Reflection of the coordinate convention is immaterial.

The [mask lists](seven.js) and [integer check](upper.py) explicitly realize exactly these vertex sets by the selected sums. In these four shapes the empty group never occurs.

### Where the square root of two enters

The centered sums for HBCDEF, HBCD and HCDE form an equilateral triangle of side two. They are $(1,1,1)$, $(-1,1,1)$ and $(0,\phi,\phi^2)$. All three include H. We want to slide that whole triangle until its three corners become perpendicular radius vectors. The complementary groups will give the opposite face.

Replace H by A and G, with $A+G=H$. Choosing A alone in place of H subtracts G from each of the three points. Put

$$
G=(0,1-k,1-l),\qquad A=(0,k,p+l).
$$

The three new centered positions are

$$
u=(1,k,l),\quad v=(-1,k,l),\quad w=(0,k+p,l+q).
$$

The equations for orthogonality are $k^2+l^2=1$ and $pk+ql=-1$. These also imply that all three squared lengths equal 2. Expand the two perpendicular projections of $(k,l)$.

$$
(pk+ql)^2+(qk-pl)^2 = (p^2+q^2)(k^2+l^2)=3.
$$

The first square accounts for one, so **the remaining square must be two**. Either sign works. We take the positive one.

$$
k=\frac{-p+\sqrt2\,q}{3},\qquad
l=\frac{-q-\sqrt2\,p}{3}.
$$

That earns $\sqrt2$ for this split. We make no claim that every seven-arrow realization must use this number.

| Opposite pair | First group | Complement |
| --- | --- | --- |
| $u,-u$ | A B C D E F | G |
| $v,-v$ | A B C D | E F G |
| $w,-w$ | A C D E | B F G |

Those are six nonempty groups. Three perpendicular radius vectors and their negatives are a regular octahedron. The old four solids survive by replacing every occurrence of H by A **and** G. Their common center is unchanged.

### An extra property

All 128 possible sums in this construction are distinct. The old six arrows span the six rational directions $e_i,\phi e_i$ because sums and differences of their three pairs isolate them. The new arrow G has a coordinate outside $\mathbb Q(\sqrt5)$, since $\sqrt2$ is outside that field. A seventh rationally independent direction follows.

The computer checks the 128 words with exact coefficients. [Split.lean](Split.lean) verifies that the coefficients of $1,\phi,\sqrt2,\phi\sqrt2$ are faithful by integer descent. Consequently, sharing the exact sum with someone who knows the code could disclose the votes. The experiment is for fictional groups. A public Hold can omit the geometry entirely.

## Why six are impossible

This is a computer-assisted proof. The argument here reduces arbitrary real arrows to finite sign choices. The companion programs check those choices. No coordinate grid, rounding tolerance or limit on arrow lengths is assumed.

### 1. A dodecahedron already consumes six rational directions

Suppose a dodecahedron occurs. Apply the same rotation or reflection and positive scale to every arrow so this dodecahedron, relative to its own center, has vertex set

$$
D=\{(\pm1,\pm1,\pm1)\}\ \cup\
\{\text{cyclic rotations of }(0,\pm(\phi-1),\pm\phi)\}.
$$

All signs are independent. Only a difference of two group sums is needed to see that $2e_i$ and $2\phi e_i$ are in the rational span of the arrows. Flip one cube sign for the former and one long rectangle sign for the latter. These six vectors are independent over the rationals since $\phi$ is irrational. Thus at least six arrows are required.

If there are exactly six, they form a basis over the rationals of $V=\mathbb Q(\phi)^3$. In particular, every point in V has unique rational coordinates in this arrow basis. The statement is about rational coefficients. The physical space still has three real dimensions.

### 2. A seat can cut the dodecahedron in just twelve ways up to reversal

Write $B$ for the linear map taking the six rational coefficients to the arrow sum. If $c$ is the center of the chosen dodecahedron then $c$ is the midpoint of two sums and belongs to V. For each $d\in D$ there is a binary word $b_d$ with $B b_d=c+d$. Opposite words add to the same vector $2B^{-1}c$.

Each seat must vary somewhere, since otherwise the differences span at most five rational directions. Hence every coordinate of the common word sum is 1. Each row of $F=2B^{-1}$ takes values $+1$ or $-1$ on every dodecahedral vertex d.

To classify such a row f, write $x_i=f(e_i)$ and $y_i=f(\phi e_i)$. Flipping one cube sign shows that $x_i$ is 0, 1 or −1. Taking signs that align all nonzero terms gives $\sum|x_i|=1$. Reverse the row if needed. Thus x is one of the three positive coordinate vectors.

Each cyclic rectangle requires both the sum and difference of $y_i-x_i$ and $y_{i+1}$ to be signs. Exactly one of these two terms is zero and the other is 1 or −1. Each $y_i$ is therefore in $\{-1,0,1\}$. Testing the 81 possibilities for $(x,y)$ leaves exactly 12. For example if $x=(1,0,0)$ the options for y are $(0,0,\pm1)$ and $(1,\pm1,0)$. The other eight follow by cycling coordinates.

Six basis rows must be distinct even up to sign. Seat order and row reversals preserve the search for axes below. There are now only $\binom{12}{6}=924$ cases.

### 3. An octahedron needs a triangle of compatible axes

Let $z\pm u,z\pm v,z\pm w$ be the three opposite pairs of a regular octahedron, with arbitrary center z. Its half-diameters must be perpendicular and have equal positive length. Since these points are sums, all half-diameters lie in V.

The two endpoint words of each pair have the same sum $2B^{-1}z$ by uniqueness. A sum coordinate of 0 or 2 means the bit is fixed in all three pairs. A coordinate of 1 means each pair differs in that bit. Consequently $Fu,Fv,Fw$ have entries in $\{-1,0,1\}$ and the **same set of nonzero positions**. This is their support. It must contain at least three coordinates, since two arrow directions cannot span three perpendicular axes.

For an invertible F and a fixed support, enumerate every sign pattern on that support up to overall negation. Map it back by $4F^{-1}$, a uniform scaling of the actual axis. The factor 4 clears denominators in every invertible case, verified by matrix multiplication. No location of z has to be guessed.

Join two directions when they have equal squared lengths and dot product zero. For all 494 invertible cases and all 42 supports per case, the largest degree is **one**. A triangle would require degree at least two at each of its three vertices. There is none. This proves the lower bound of seven.

| Exact check | Count |
| --- | ---: |
| Row selections | 924 |
| Singular selections | 430 |
| Invertible selections | 494 |
| Supports tested over the invertible selections | 20,748 |
| Candidate axes up to reversal | 162,032 |
| Equal-length pairs tested | 72,870 |
| Perpendicular equal-length pairs | 11,580 |
| Compatible triples | 0 |

### And there really are 17

For each invertible choice, form the 64 signed sums of its six inverse columns. Sort the squared distances to the center with multiplicities. The resulting 17 different records prove there are **at least** 17 geometric types. Within each record we match the columns to a representative by a signed permutation and compare **every dot product**. This proves there are at most 17. The equivalence here allows orthogonal motions, reordering and reversing arrows, with the chosen dodecahedron normalized.

The multiplicities are 1, 1, 6, 6, 10, 10, 10, 30, 30, 30, 30, 30, 60, 60, 60, 60 and 60. They sum to 494. No 17 was supplied to the search to select these types. The replay asserts the count after discovering them.

## Why simply deleting an original arrow fails

The published twelve arrows are the six original H through F directions above and their negatives. The six positive representatives are independent over the rationals. Every group sum has a unique six-coordinate word in $\{-1,0,1\}^6$. Removing any arrow cuts the available width on one coordinate from two to at most one.

Opposite vertex pairs still have a common word sum. In each coordinate, the three endpoint differences must have the same parity as that sum. For an odd sum the allowed differences are ±1. For an even sum they are 0 or ±2. When at least one coordinate is odd, no block admits a compatible triple of equal perpendicular directions. In the all-even case a deleted coordinate would have difference zero on every axis. Trying each of the six such forced zeros again gives no triple.

The full box does contain octahedra. The independent enumeration finds 20 unordered triples of axis directions up to reversal, each using a difference of magnitude 2 on **every** one of the six coordinates. All twelve arrows really are required if removal is the only operation.

## Next constraint

[Equal-length arrows](../equal/README.md) change the minimum. Requiring the old absolute locations or one common group size are separate questions.
