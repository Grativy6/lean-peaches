# How many arrows does a solid need?

[Gallery](../index.html) · [The original twelve](../solids/README.md) · [Proof map](MAP.md) · [The measurement problem](../handoff/README.md)

Choose a fixed list of arrows. A group adds each of its members’ arrows once. Can the resulting positions include all five regular Platonic solids? Try tightening one condition at a time. Unless indicated, work in three dimensions. Different groups may reach the same position.

| New constraint | Result | Explore | Check |
| --- | --- | --- | --- |
| Redesign the arrows freely | Seven are necessary and sufficient. Simply removing arrows from the original list requires all twelve. | [The seventh arrow](seven/index.html) | [Argument](seven/README.md) |
| Make every arrow the same length | Eight in 3D. Seven suffice in 4D and fewer cannot work. | [One chair for a dimension](equal/index.html) | [Argument](equal/README.md) |
| Also require one center | Nine are necessary and sufficient in 3D. The solids can still have different sizes. | [Nine arrows, one center](center/index.html) | [Argument](center/README.md) |
| Also require one common edge length | **10 to 12**. A general exclusion of nine and a construction with twelve. | [Twelve arrows](twelve/index.html) | [Lower bound](nine/PROOF.md) · [Construction](twelve/README.md) |
| Keep the six starting directions, midpoint and relative scale specified in the search | **12 exactly**. The 32 remaining eleven-arrow patterns all fail. | [Eleven-arrow hinge](hinge/index.html) | [Reduction](hinge/PROOF.md) · [Exclusion](twelve/SEARCH.md) |

## Follow the common-edge question

1. Start with [the original thirteen](edge/index.html). Those arrows support 24 drawings, and every arrow is needed for that particular list.
2. [Follow five cube diagonals](nine/index.html) into one of the last rejections for nine. The [full argument](nine/PROOF.md) includes all other cases, including shifted centers.
3. [Turn the icosahedron](turn/index.html) with ten arrows. Then [let all five extra arrows help](hinge/index.html) from the start. This reduces the fixed-frame question to [32 patterns](hinge/REMAINDER.md).
4. [Turn the last six arrows](twelve/index.html). The three pairs can turn while the 50 selected corners hold still. The [exact witness](twelve/README.md) works in both problems.

In the [original thirteen-arrow drawing](edge/index.html), choose **Compare cubes**, then switch between cubes 2 and 3. Five of the six cubes sit inside a smaller dodecahedron. The sixth meets it at just two opposite points.

Fourteen corners of the large dodecahedron have a unique history. Those corners form seven opposite pairs. Each arrow belongs to exactly one end of each pair. Every arrow is needed to preserve this particular drawing. The full enumeration also rules out dropping an arrow and changing the center and scale.

## How strong are the results?

The Lean files check the constructions, specific arithmetic and selected finite parts of the lower bounds. The minimum proofs include mathematical reductions and separate exhaustive programs. See the [replay map](MAP.md) for that division of work. Fifty counts the vertex appearances over five solids. Some earlier displays reused positions among solids. The shared edge and center force fifty distinct positions.

## Unresolved

Can ten or eleven equal arrows give all five solids a common center and edge when all directions, the center and relative scale may change? The twelve-arrow minimum depends on [the fixed frame](twelve/SEARCH.md#claim-and-scope).
