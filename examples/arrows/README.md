# How many arrows does a solid need?

[Gallery](../index.html) · [The original twelve](../solids/README.md) · [Proof map](MAP.md) · [The measurement problem](../handoff/README.md)

Choose a fixed list of arrows. A group adds each of its members’ arrows once. Can the resulting positions include all five regular Platonic solids? Try tightening one condition at a time. Unless indicated, work in three dimensions. Different groups may reach the same position.

| New constraint | Result | Explore | Check |
| --- | --- | --- | --- |
| Redesign the arrows freely | Seven are necessary and sufficient. Simply removing arrows from the original list requires all twelve. | [The seventh arrow](seven/index.html) | [Argument](seven/README.md) |
| Make every arrow the same length | Eight in 3D. Seven suffice in 4D and fewer cannot work. | [One chair for a dimension](equal/index.html) | [Argument](equal/README.md) |
| Also require one center | Nine are necessary and sufficient in 3D. The solids can still have different sizes. | [Nine arrows, one center](center/index.html) | [Argument](center/README.md) |
| Also require one common edge length | Nine to thirteen inclusive. The previous nine fail. The thirteen here yield exactly 24 different drawings. | [Five solids, one ruler](edge/index.html) | [Argument](edge/README.md) |

In the last drawing, choose **Compare cubes**, then switch between cubes 2 and 3. Five of the six cubes sit inside a smaller dodecahedron. The sixth meets it at just two opposite points.

Fourteen corners of the large dodecahedron have a unique history. Those corners form seven opposite pairs. Each arrow belongs to exactly one end of each pair. Every arrow is needed to preserve this particular drawing. The full enumeration also rules out dropping an arrow and changing the center and scale.

## How strong are the results?

The Lean files check the constructions, specific arithmetic and selected finite parts of the lower bounds. The minimum proofs include mathematical reductions and separate exhaustive programs. See the [replay map](MAP.md) for that division of work. Fifty counts the vertex appearances over five solids. Some earlier displays reused positions among solids. The shared edge and center force fifty distinct positions.

## Unresolved

A different set of nine equal arrows for the last problem would have to satisfy an integer relation. At the natural midpoint there are still rank-six families to examine. At other centers there may be several representations of a midpoint. [The restricted exclusions](edge/EXCLUSIONS.md) leave both possibilities open.
