# The tetrahedron needs at least three masks

[Main proof](PROOF.md) · [Finite checks](tetra.py) · [Run](faces.log)

Keep the first six arrows, center and edge scale of this study. Assume a completion exists. Thus two groups of extras with opposite shifts $h,-h$ supply I. The result here concerns which groups of the five extras can supply the tetrahedron T in the same solution.

A single group cannot carry all four T tips. Their sum is zero so the shift would lie in $K^3$. But the three pair sums from one T corner are perpendicular radii of length $\sqrt2 p$ and cannot all have coordinates in K. If two masks suffice, assign each tip to one. The possible splits are two pairs or three and one.

## Two pairs

Opposite edges of a regular tetrahedron are perpendicular. Each pair must use a directed difference of H of length $2p$. [The chord check](tetra.py) verifies that up to the signed symmetries of H and exchanging the pairs, the 120 perpendicular ordered pairs reduce to directions along the first and second coordinate axes.

The edge midpoints are opposite and lie on the third axis. Their squared length is $p^2/2$. With $n=(0,0,p)$ the shifts are

$$
 Z=(-x\pm\sqrt2 n)/2,\qquad Z'=(-y\mp\sqrt2 n)/2 ,
$$

where $x,y$ sum the two starting points of each edge. The generator tries all 16 sums for each direction, both signs and all 64 values of h. It verifies that $x+y$ is never a rational multiple of h. The opposite non-K parts thus force the four masks for $h,-h,Z,Z'$ to be independent.

## Three and one

Three corners carried by one group must again start from an H triangle of side $2p$. Use the same normal and eight representatives as in [the O face test](FACES.md). For the sum s of the three starting points, $n=(p,p,p)$ and remaining starting point b the two shifts must be

$$
 Z=(-2s\pm\sqrt2 n)/6,\qquad Z'=(-6b\mp3\sqrt2 n)/6 .
$$

The T face centroid is one third of the opposite radius in the reverse direction, giving the coefficients above. If the fourth mask v depends on the first three $x,y,u$, its coefficients would satisfy $v=\alpha x+\beta y-3u$ and $-(s+b)=(\alpha-\beta)h$. In the six F coordinates, $s+b$ is integral with magnitude at most two in every place. Hence $\alpha-\beta$ could only be $0,\pm2,\pm4$. The exact mask enumeration finds no such dependent quadruple.

## Four independent masks

Both extra shifts for T are nonzero. Run the same 5,202 independent four-row patterns as in the O face test. The matrix norm equations are unchanged. Replace the final radius screen by the requirement of six O positions. The rank bound for the prescribed vectors is computed by expanding the determinant into its K and $\sqrt2 K$ parts. This covers $32,768+65,536=98,304$ geometric inputs. The [run](faces.log) leaves 256 cases for the final radius test, then none.

Consequently T needs three masks (one edge and two single corners) or four masks (four singles). These are lower bounds on the number of groups. They do not require different groups across all the solids. In this particular setup the two opposed I shifts cannot supply even one O or T corner. Their translated positions lie in $\Lambda$, where the mean squared norm of the [main proof](PROOF.md) is integral. For T it would have to be $3/4$. For O it would have to be 1, so the six integral coordinates would have to be a signed unit vector, with squared length $L\ne2p^2$.
