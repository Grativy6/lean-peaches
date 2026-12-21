# The cube that turned into a pentagon

[Turn the five diagonals](index.html) · [Why nine fail](PROOF.md) · [What we tried with ten](TEN.md) · [Checks and replay](MAP.md)

18 December 2026 · Chris Pang and Hearthline_Codex-Math investigated the remaining dependent nines.

**Nine are impossible. Twelve suffice.** The lower bound is computer-assisted. The [twelve-arrow construction](../twelve/README.md) leaves the unrestricted minimum between 10 and 12.

## One set of arrows, one ruler

Choose fixed nonzero arrows of the same length in ordinary three-dimensional space. Each point is the sum of a nonempty group of those arrows, each used at most once per group. Different groups may reach the same point. Leave any unwanted sums unused.

Can we draw a regular tetrahedron, cube, octahedron, dodecahedron and icosahedron with all their vertices among those points? They must have one common center and the same positive edge length. Each solid may turn freely. The arrows themselves stay fixed. Their length need not equal the edge.

[Nine worked when the solids could each choose a scale](../center/README.md). A [thirteen-arrow example](../edge/index.html) works with the shared ruler. The old nine could not simply be regrouped. That left a real loophole. A different set of nine could have arithmetic relations, letting several groups describe the same place or the same center.

## The last five lines

In the last branch of the shifted-center search, fourteen candidates survived the first tests. Thirteen would place a point on a sphere exactly halfway between two different points on the same sphere. The midpoint of such a chord is strictly inside.

One candidate left. Five lines through the center. Each reaches the correct radius for opposite cube corners. We only need four.

Put $\phi=(1+\sqrt5)/2$ and $p=\phi-1$. The edge is $2p$. Take these ends of the lines, in order.

| End | $x$ | $y$ | $z$ |
| --- | ---: | ---: | ---: |
| A | $1$ | $0$ | $-p^2$ |
| B | $p$ | $p$ | $p$ |
| C | $-p$ | $p$ | $p$ |
| D | $-1$ | $0$ | $-p^2$ |
| E | $0$ | $-p^2$ | $-1$ |

Each has squared radius $3p^2$. Each satisfies $y-pz=p^3$. Join them in order and **every side is exactly the requested edge length**. Skip one and the distance is exactly 2. The ratio of diagonal to side is $\phi$. We found a regular pentagon in a plane.

Here is the catch. Distinct body diagonals of a cube must have absolute cosine $1/3$. An adjacent pair in the pentagon passes. A skip pair has absolute cosine $\sqrt5/3$. Flipping an endpoint cannot change the absolute value. So the compatible pairs form the cycle A–B–C–D–E–A. There is no triangle of compatible lines, let alone the four mutually compatible lines of a cube.

This pentagon explains **one final rejection**. It takes the other cases too to rule out every nine.

## Where the extra room went

| Position of the common center | What had to be allowed | Result |
| --- | --- | --- |
| Half the total arrow sum | 546 possible families of dodecahedron signs, with continuous choices still available | Every family fails, including the dependent ones |
| Elsewhere, two midpoint descriptions | Some radii can omit a whole block of arrows | No completion |
| Elsewhere, two independent differences between descriptions | 18,826 possible patterns after initial tests | The last fourteen fail as above |

The [proof](PROOF.md) includes the reduction to these cases, the earlier results used and the checks on exact arithmetic. [Lean and lean4lean](extra-lean.log) checked 17 named algebra and geometry results, including the pentagon and a sum of squares that would have to be $-1$. The enumeration and its coverage rely on separate programs and written arguments.

## Unresolved

Can a new set of ten or eleven work? [The attempt with ten](TEN.md), [the turned icosahedron](../turn/README.md) and [the later search](../twelve/SEARCH.md) constrain a specific six-arrow frame. The unrestricted question allows different starting arrows, center and relative scale.
