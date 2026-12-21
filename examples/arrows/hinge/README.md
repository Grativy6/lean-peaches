# Eleven arrows and a hinge

[Turn the last two arrows](index.html) · [The reductions](PROOF.md) · [The octahedron test](FACES.md) · [Checks and replay](MAP.md)

18 December 2026 · Chris Pang and Hearthline_Codex-Math asked how five extra arrows can help with the icosahedron from the beginning.

**Eleven produce four complete solids with one continuous degree of freedom left.** The [next study](../twelve/SEARCH.md) rules out completing all five under the fixed starting conditions. The [unrestricted bounds](../README.md) are 10 to 12.

In the [last experiment](../turn/README.md) the eleventh arrow would have been added to ten fixed arrows. Here all five extra arrows can be chosen together. We keep the first six directions, the center halfway along their total, and the ruler. In this frame we found three necessary conditions for a solution.

* The icosahedron must use the original orientation. Two **opposite shifts** of the starting pattern must already cover its twelve corners, six from each.
* The six octahedron corners need **at least four different groups** of the five extras. If four groups suffice, the two double assignments must trace opposite parallel edges.
* The four tetrahedron corners need [at least three groups](TETRA.md). The two shifts covering the icosahedron cannot supply even one corner of the octahedron or tetrahedron.

An extra group is a subset of the five new arrows. Different groups of the original six can give different points under the same shift. These computer-assisted necessary conditions lead to [32 patterns](REMAINDER.md).

## The construction

Every nonempty group adds its members once. No arrow changes between solids. Set $\phi=(1+\sqrt5)/2$, $p=\phi-1$, $L=1+p^2$. Use common edge $2p$ and arrow length $\sqrt L$. Our first six arrows in order are

$$
 (0,1,-p),\ (0,1,p),\ (-p,0,1),\ (p,0,1),\ (-1,p,0),\ (1,p,0).
$$

Their 64 subset sums centered at $(0,\phi,1)$ give the starting pattern H. It contains the cube $(\pm p,\pm p,\pm p)$ and the dodecahedron consisting of $(\pm1,\pm1,\pm1)$ and the cyclic placements of $(0,\pm p,\pm\phi)$. All signs here are independent. In this section coordinates of corners are relative to the center.

Take $h=(1,1,-1)$ and $Z=(q,q,q)$, with

$$
 q=\frac{\sqrt2\,p-L}{3},\qquad
 x=\frac{3(1+q)}8,\qquad y=\frac{3(q-1)}4,\qquad
 r=\sqrt{\frac{L-2x^2-y^2}{2}}.
$$

Choose the five extras $a,b,c,d,e$ by

$$
 a=(x+r,x-r,y),\qquad b=h-a,\qquad c=Z-a,\qquad W=-h-c,
$$
$$
 d=W/2+t,\qquad e=W/2-t,\qquad
 t\perp W,\qquad \|t\|^2=L-\|W\|^2/4 .
$$

Both square roots have strictly positive radicands, also certified by the interval calculation. The choice of $x,y$ gives $2a\cdot h=\|h\|^2$ and $2a\cdot Z=\|Z\|^2$. Thus $a,b,c$ have squared length L. Also $\|W\|^2=L+2q$. The last two arrows always have squared length L and sum W. Their tips can swing around W.

| Extra group | Shift of H | What it supplies |
| --- | --- | --- |
| None | $0$ | 8 cube and 20 dodecahedron corners |
| $a+b$ | $h$ | 6 icosahedron corners |
| $c+d+e$ | $-h$ | The other 6 icosahedron corners |
| $a+c$ | $Z$ | One triangular face of the octahedron |
| $b+d+e$ | $-Z$ | The opposite face |

The triangle starts at the cyclic placements of $(0,p^2,1)$ in H. After the shift the three points have squared lengths $2p^2$ and pairwise dot products $3q^2+2Lq+p^2=0$. These are the three perpendicular octahedron radii we were missing before. The old icosahedron consists of the first six arrows and their negatives as radius vectors. Since $h\in H$, adding $h$ to the opposite sign word with a single sign flipped produces one tip on each line. The reverse gives the remaining tips.

All 46 corners remain available for **every** angle. The [group list](hinge.log) gives one nonempty subset per corner. For instance, mask 1795 means $1+2+c+d+e$ in the list order, with bit zero denoting arrow 1. The extra arrows have total zero. Any corner reached using only the initial six can also be reached by adding all five extras.

## Why the hinge cannot finish the tetrahedron

The tetrahedron needs squared radius $T=3p^2/2$. The 1,024 masks selecting both or neither of d and e never reach it. The other 1,024 form 512 opposite pairs. Pick the member using d. It has position $K_i+t$, where $K_i$ is fixed. Let $P_i$ be the orthogonal projection of $K_i$ into the plane perpendicular to W. Write $R=\|t\|^2$ and $g_i=\|K_i\|^2+R-T$.

Hitting the sphere means $2t\cdot P_i=-g_i$. Of the 512 lines this describes in the turn plane, 166 cut the circle in two points and all others miss it strictly. For two hits at once, the following identity is necessary, including if the projected normals are parallel.

$$
 4R\left(\|P_i\|^2\|P_j\|^2-(P_i\cdot P_j)^2\right)
 =\|g_iP_j-g_jP_i\|^2 .
$$

This is the vanishing of the Gram determinant of three vectors in a plane. [The interval verifier](hinge.py) separates the two sides for **all 13,695 pairs**, using integer arithmetic rounded outwards at $10^{-40}$. The absolute gap always exceeds $0.000003$.

This gives exactly **332 distinct angles** in one full turn of the labeled arrows. At each, two opposite points reach the sphere. A regular tetrahedron has no opposite corners. It can use only one of the two. The word “exactly” concerns this construction. It does not count the possible solutions of the full eleven-arrow problem.

## Unresolved

Changing the first six directions, the center or the relative scale leaves a different problem. Could ten or eleven suffice with that freedom?
