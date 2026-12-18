# Five shapes, twelve chairs

[Rotate the solids](index.html) · [Proof map](MAP.md) · [Back to four chairs](../chorus/README.md) · [Gallery](../index.html)

Pick the **tetrahedron** and choose **A E I**. Switch to the cube, then the dodecahedron. The highlighted corner stays put. The other corners change around it.

All the examples use the same fictional rule. Everyone must agree to the proposed use of a song. A group is the set of musicians whose answer is currently No. Each group shown here leaves a public Hold. One No is enough to stop the action, whatever its arrow looks like.

## First try counting differences

Imagine everyone except one person says Yes. A Hold after that request reveals exactly the omitted person's No bit. Compare the possible answer lists using one coordinate per seat and the squared Euclidean distance between their zero-one vectors. It is simply the number of different answers.

Four chairs already give three solids under this rule.

| Allowed No sets | What the lists look like | Shape |
| --- | --- | --- |
| One of four | Four unit vectors, every pair differing twice | Tetrahedron |
| Two of four | Six pairs, each opposite its complement | Octahedron |
| One fixed No, the other three free | All eight three-bit strings with a constant extra bit | Cube |

The fourth person's standing No in the cube gives us one public Hold for all eight cases. This is a choice of histories for the example. That person still has the authority to revise their answer.

There is a limit to counting. Every squared distance is an integer. Two positive ones have a rational ratio, even if the drawing is uniformly rescaled. The icosahedron and dodecahedron below each require two squared chord lengths in the ratio $\varphi^2=1+\varphi$, which is irrational. No finite number of equally weighted binary answers can preserve all those distances.

## What earns the extra scale?

Choose three coordinates, two signs and a positive parameter $t$. Assign the twelve seats all cyclic rotations of $(0,\pm1,\pm t)$. We pick the directions for the diagram. The consent rule alone supplies no directions.

Take A at $(0,1,t)$. Its distance from C at $(0,-1,t)$ is two. The squared distance from A to I at $(1,t,0)$ is $1+(1-t)^2+t^2$. To make both proposed edges equally long we need

$$
1+(1-t)^2+t^2=4 \quad\Longleftrightarrow\quad t^2=t+1.
$$

The only positive solution is $\varphi=(1+\sqrt5)/2$. Try moving the slider. The two lengths separate. The drawing keeps the original connections for comparison.

## One rule for all five

Set $t=\varphi$. Add the arrows of the people whose private answers are No. No normalization or change of unit between groups is needed.

| Selected histories | Vertices | Edges | Faces | Result |
| --- | ---: | ---: | ---: | --- |
| Each singleton | 12 | 30 | 20 triangles | Icosahedron |
| The three seats of each triangular face | 20 | 30 | 12 pentagons | Dodecahedron |
| Face triples with one seat from each rotation | 8 | 12 | 6 squares | Cube |
| Those eight triples whose coordinate product is positive | 4 | 6 | 4 triangles | Tetrahedron |
| Pairs with the same long component and opposite short components | 6 | 12 | 8 triangles | Octahedron |

The sum of three arrows on a triangular face points at its center and is three times its centroid. This gives the dual solid. For A E I the sum is $(1+\varphi,1+\varphi,1+\varphi)$. All eight sign choices occur among the cube's triples. Alternating corners give the tetrahedron. For A C the short coordinates cancel, leaving $(0,0,2\varphi)$, one of the six axial points.

The dodecahedron, cube and tetrahedron share some vertices. There are 38 distinct groups across the five displays. The drawing uses more information about distances than the raw count of differences did. It can also lose information. Opposite arrows cancel, so a sum alone is unsafe as a private record of votes.

## Check the claim at each level

[Lean](Solids.lean) proves how to recover the individual bits from hypothetical requests, the cube metric, the forced positive scale and the impossibility of preserving the two golden distance ratios with any unweighted finite binary profiles. It checks all five lists of vertex distances using exact integer pairs.

[The separate hull calculation](check.py) enumerates all supporting planes from triples of points, tests face incidences, equal edge lengths, face diagonals and the dual relationship. It uses integer pairs for $a+b\varphi$ and compares signs by squaring only when the terms have opposite signs. The browser rounds coordinates for display. Face enumeration is computational evidence outside the Lean theorems.

## Unresolved

Which other readings retain the geometry while concealing the membership of a No group? The present drawing deliberately reveals its fictional example. It gives no privacy guarantee for a live display.
