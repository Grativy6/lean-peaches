# The 32 patterns left for the icosahedron

[Result](README.md) · [Exact table](remaining.csv) · [Generate the table](remaining.py)

A five-solid drawing in this experiment needs two extra groups summing to $h,-h$ with $h\in H$. Up to symmetries of the original six directions the four possible values of $\|h\|^2$ are

$$
 7-4\phi,\quad 6-3\phi,\quad 3,\quad 2+\phi .
$$

The code verifies one orbit at each length. A mask needs at least two arrows. Exchange the two groups if needed. Let $i\le j$ count the arrows exclusive to the positive and negative group, k count those used by both, and n count those used by neither. Set $\rho=\sqrt L$ and $z$ equal to the sum of the k shared arrows. We need three disjoint groups with sums $h-z,-h-z,z$ and sizes $i,j,k$. A group of size zero must sum to zero, a singleton to a vector of length $\rho$, and a group of $m\ge2$ can realize every vector of length at most $m\rho$. For two arrows this follows by a perpendicular split. The remaining sizes follow by induction, aiming one arrow along the target and using the rest for the residual.

| $i,j,k,n$ | Upper bound on $\|h\|^2/L$ | Admitted lengths |
| --- | ---: | ---: |
| 0, 2, 2, 1 | 1 | 2 |
| 0, 2, 3, 0 | 1 | 2 |
| 0, 3, 2, 0 | 9/4 | 3 |
| 1, 1, 2, 1 | 1 | 2 |
| 1, 1, 3, 0 | 1 | 2 |
| 1, 2, 1, 1 | 3/2 | 2 |
| 1, 3, 1, 0 | 4 | 4 |
| 1, 2, 2, 0 | 9/4 | 3 |
| 2, 2, 0, 1 | 4 | 4 |
| 2, 3, 0, 0 | 4 | 4 |
| 2, 2, 1, 0 | 3 | 4 |

The numbers in the last column sum to 32. The table counts overlap and length choices. Each row still permits continuous choices of directions.

* With $i=0$, necessarily $z=h$ and the other block must make $-2h$. A negative-only singleton would require $4\|h\|^2=L$, absent from the list.
* With $i=j=1$, addition and subtraction of the two squared lengths require $z\perp h$ and $\|z\|^2=L-\|h\|^2$. A shared singleton is therefore impossible.
* With $i=k=1$, take $\|z\|=\rho$ and $h\cdot z=\|h\|^2/2$. This is possible up to $\|h\|=2\rho$. The remaining squared length is $L+2\|h\|^2$.
* With $(i,j,k)=(1,2,2)$ the exclusive blocks have total length at most $3\rho$ to make their difference $2h$. Take the positive-only arrow along h. Then $\|z\|=|\|h\|-\rho|$ and the negative block needs length $|2\|h\|-\rho|$, both attainable.
* With $k=0$ the shorter exclusive block sets the limit. For $(2,2,1)$ choose z perpendicular to h. Averaging the two required squared lengths proves optimality.

The [hinge](README.md) is in row $(2,3,0,0)$ at $\|h\|^2=3$. The [octahedron test](FACES.md) excludes that particular strategy of carrying a whole face with one shift. The remaining problem is to realize all three of the following with the **same five** extras.

1. Opposite shifts of one of the 32 types.
2. Four, five or six masks covering the octahedron. Two double assignments must be opposite parallel edges. No mask can supply opposite corners.
3. [Three or four masks](TETRA.md) supplying four tetrahedron points with squared radius $3p^2/2$ and all six mutual dot products $-p^2/2$.

The [next search](../twelve/SEARCH.md) tests the conjunction and excludes all 32 patterns in this frame.
