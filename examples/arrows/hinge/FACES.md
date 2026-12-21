# How many octahedron corners can share an extra mask?

[Main reduction](PROOF.md) · [Construction](README.md) · [Reproduce](MAP.md)

Assume all five solids occur in the fixed frame. The main reduction requires two binary masks of the five extras with opposite shifts $h,-h$ for $h\in H$. Each uses at least two extra arrows. A single mask cannot supply three octahedron corners under this assumption of a complete solution. Our [four-solid example](README.md) demonstrates what can happen without a tetrahedron.

Any three octahedron corners either form a face or contain two opposite vertices. We test both cases. Throughout, the word rank in this section refers to the rational rank of the masks imposing the chosen shifts.

## A common face

A face translates an equilateral triangle in H of squared side $4p^2$. [faces.py](faces.py) counts 160 such triangles. Subtracting their centroids gives twenty patterns in a single orbit of the diagram symmetries, with eight translates each. Choose the pattern from the cyclic triangle on $(0,p^2,1)$. Its normal is $(1,1,1)$. If s is the sum of the three initial points, the shift must be

$$
 Z=(\pm\sqrt2\,p(1,1,1)-s)/3 .
$$

Indeed the centroid of three orthogonal radii of squared length $2p^2$ has squared length $2p^2/3$. This gives both orientations of that face. Z lies outside $K^3$, so its mask is independent of the first two.

For every point $a$ of the initial triangle one must have $-a-Z=b+Z'$ with $b\in H$. Try every candidate $Z'=-a-b-Z$, including choices where the three opposite vertices use different masks. This gives 155,648 ordered configurations after identifying duplicate coordinate data.

### Four independent masks

For the masks prescribing $h,-h,Z,Z'$ enumerate the multisets of their five binary columns. This accounts for permutations of the extra arrows. Complete independent rows with one coordinate row and check the integer inverse identity. There are 5,202 different tables after combining the h and $-h$ coefficients and sorting the resulting expressions.

After clearing a denominator D each extra arrow has form $(m_j+u_j t)/D$ with $m_j$ an integer combination of $h,Z,Z'$ and t itself an extra arrow. Its length gives

$$
 2u_j m_j\cdot t=(D^2-u_j^2)L-\|m_j\|^2.
$$

[rank4.cpp](rank4.cpp) tests these equations modulo 10009 using verified roots of the two defining quadratics for $\phi,\sqrt2$. All denominators are units. To reject inconsistency we first need an upper bound on the true coefficient rank. Use the smaller of the ranks of the active integer combinations and the span of the three known vectors. The former is preserved by this prime since the entries have magnitude at most six. For the latter the generator uses the exact expansion of the determinant in K and $\sqrt2 K$, with separate tests for parallelism. A rank increase in the augmented matrix when the coefficient upper bound is reached excludes a solution. At rank three the unique t must have squared length L. At full coefficient rank two, try each possible T point. Its norm adds one row. An additional row either raises the rank to three and determines t, or it remains in the known span when its reduced rank stays two **only if it is dependent in the exact system**.

There is one more way to reject the apparent inconsistency safely. Let $B t=c$ consist of the two independent rows and the added row, and let $n$ be the cross product of the first two coefficient vectors. Every true solution satisfies
$\|\operatorname{adj}(B)c\|^2=L\det(B)^2$,
even at singular B. If the reduced third equation becomes inconsistent at rank two, the left vector is a nonzero multiple of n and the right side vanishes. The code retains any case with $n\cdot n=0$ in the residue field before using this test.

Of the 155,648 frames, 384 table and frame combinations reach the last radius test. None supplies four tips. For 192 remaining apparent inconsistencies at coefficient rank one, [rank_one.py](rank_one.py) checks the vanishing of every two-column coefficient minor exactly in $K(\sqrt2)$, confirming inconsistency since the reduced augmented rank is higher.

### Dependent fourth masks

For any dependent choice $Z'$ we have $Z+Z'=\lambda h$ for rational $\lambda$ by comparing the non-K parts. The coefficients of $-a-b$ in the F basis are ternary, while h has all six coordinates equal to $\pm1/2$. Therefore either $\lambda=0$ or $a=b=\pm h$. Of the three distinct initial points at least one is not $\pm h$. If no independent fourth choice occurs, some mask gives $-Z$. Reusing it with the negatives of the three starting points supplies the entire other face.

Thus it suffices to test dependent arrangements for $h,-h,Z,-Z$. The generator finds 70 mask patterns. Reversal of either pair and actual symmetries of H reduce the geometric choices to 120 representatives. Each arrow is now an integer combination of $h,Z$ and two free arrows $X,Y$ of squared length L. [arc.cpp](arc.cpp) first tests any fixed rows.

For all surviving patterns except one, at least three arrows have the same dependence on the free variables up to reversal. Orient them to look like $v,v+J,v+K$. Equal lengths require $2v\cdot J=-\|J\|^2$ and $2v\cdot K=-\|K\|^2$. Intersect these planes with the sphere. The two possible signs of the normal component are both used. For a nearly singular pair of equations the code requires a strict separating inequality or retains the case as unresolved. No unresolved case was discarded. The remaining two arrows have a fixed signed sum and hence move on a circle.

The exceptional pattern is checked by name and coefficients in the generator. It uses $X,Y,h-Z+Y,h+Z+X,-h-X-Y$. Write $J=h+Z$, $K=h-Z$, $U=X+J/2$, $V=Y+K/2$. Then

$$
 U\perp J,\quad V\perp K,\quad \|U\|^2=L-\|J\|^2/4,\quad
 \|V\|^2=L-\|K\|^2/4,\quad
 U\cdot V=(L-\|U\|^2-\|V\|^2)/2 .
$$

Run around the U circle. Project U onto the K-perpendicular plane and call the result B. The V component along B is fixed by the last dot product. Both signs of the remaining component along $K\times B$ are covered. Small denominators trigger subdivision.

Each circle is covered by both signs of $((1-t^2)e+2tf)/(1+t^2)$ for $-1\le t\le1$, using perpendicular equal-length radii $e,f$. The program encloses all expressions by intervals with integer endpoints in units of $2^{-44}$. Products use signed 128-bit intermediates. Integer square root bounds are checked by squaring. Clipping an arrow coordinate to $[-2,2]$ is safe by its prescribed norm. An interval can be discarded when fewer than four possible T points remain or no four have all six possible squared edges. The depth limit returns an unresolved case, never a successful exclusion. [All 8,400 pattern and frame pairs](faces.log) close by depth 13 or earlier.

## An opposite pair and one more corner

Suppose the opposite pair starts at $x,y\in H$. Then its shift is $-(x+y)/2$, its difference has squared length $8p^2$, and a third point would have to be on the same sphere and perpendicular to the radius through x. [square.py](square.py) tries the H pairs directly. There are sixty possible translated squares up to location before symmetry, each with both of the other two points present. Symmetry reduces their shifts to $(p,0,0)$ and $(1,0,0)$. Their respective normal axes are the first and second coordinate directions. The required pole along the positive normal lies outside W. Try all 64 starting positions for that pole.

The square shift cannot be a rational multiple of h since no point of H is on the coordinate axis. Thus its mask and the two initial I masks are independent. The pole requires a fourth independent mask. We use the same four-mask test with these new input vectors. There are 8,192 frames and none survives.

## Even a shared diameter fails

If a single extra mask supplies two opposite O tips, its shift must be $-(x+y)/2$ for their two starting points in H. The same sixty shifts just enumerated apply, even if the remaining O tips use a different square. Use the representatives $(p,0,0)$ and $(1,0,0)$ as before. Neither is a singleton of length $\sqrt L$ and neither is a multiple of h. The two I masks and this mask are independent. [diameter.py](diameter.py) reduces the choices of h by the stabilizer of the prescribed shift and exchange of h with $-h$. This gives fourteen choices for each representative, producing 2,912 tables for the [two-free-vector tests](PROOF.md#three-independent-masks).

The opposite pair in question has expressions already in W, without any dependence on the two free arrows. Hence in the branch where all O opposite pairs cancel identically it is safe to require at least one constant O line. The code puts these lines first and requires the lowest index in the triple to be one of them. The same coefficient bounds and fourteen primes apply.

When any O pair needs a further relation, the other program leaves 1,112 rows and 352 distinct ordered parameterizations. Unit denominators fall under the test at two in the main proof. Every other parameterization has primitive heights $(-1,0,0,0,1)$ up to permutation, and no zero-height T point. Again T would require two. [Replay](diameter.log).

## Two disjoint edges

Assume disjoint edges of the putative octahedron are each supplied by one mask. If the edges are not parallel, they must take the form $(A,B)$ and $(-A,C)$, with A, B, C mutually perpendicular radii. Indeed if they use the same two axes, disjointness forces opposite edges.

The differences $u=A-B$ and $v=-A-C$ are short H chords with $u\cdot v=-2p^2$. [edges.py](edges.py) verifies that the 120 ordered pairs of this kind are a single orbit. Use the canonical triangle $P_0,P_1,P_2$ for the face $A,B,-C$. Its centroid after placement has the same two choices as in the first case. If $x,y$ are the H points for $A,-A$, then $x-u,y-v$ must also belong to H. Exclude $x+v\in H$ or $y+u\in H$ since these already give a shared face, even if some other encoding of that face was intended. This leaves eight choices on each side.

The two new shifts add to $-x-y$. The test verifies this can never be $0$ or $\pm2h$, the only possible rational multiples of h. Both shifts have a nonzero part outside W, equal and opposite. Their masks must therefore be independent modulo the two I masks. Running [the same four-mask calculation](rank4.cpp) on these $64\cdot8\cdot8\cdot2$ configurations leaves no survivors.

## What is left

No extra mask in a solution can supply three O vertices, or even two opposite ones. If only three masks covered O, assign each tip to one of them. Each mask must give an edge. All three disjoint edges would have to be parallel, whereas only two edges of an octahedron can have a given direction. Thus **at least four masks** are required. With exactly four, the two double assignments must be opposite parallel edges. With five there is just one double assignment. Six singles are also possible as a pattern. Actual realizability with the other four solids remains open.
