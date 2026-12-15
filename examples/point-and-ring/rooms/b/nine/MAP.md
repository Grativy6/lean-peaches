# Nine tens can hide 8, 11, 11 · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Fifth](Fifth.lean) · [MissingTriple](MissingTriple.lean)

**Checks and data**　[check.py](check.py) · [missing.board.json](missing.board.json) · [read.py](read.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Independent check of the Porch constant

For each of the two gap types, [check.py](check.py) inverts the nine-by-nine real trigonometric evaluation matrix over the exact number field with elements $a+b\sqrt3$ for rational $a,b$. It computes the cardinal functions' signs by counting roots crossed inside one turn, then reconstructs the signed sums. It also tests both original examples and the three missing interpolation rows.

The sign is constant on each open gap because the eight distinct zeros of a cardinal function exhaust its degree-four zero budget. Rotations by 120° and reflection give two gap types. Center a wide gap at zero. In basis order $1,\cos t,\sin t,\ldots,\cos4t,\sin4t$, three times the sum of the absolute cardinals has coefficients

- Old six · $(1,2\sqrt3,0,\sqrt3-1,0,1,0,1+\sqrt3,0)$.
- Added three · $(0,0,0,2,0,1,0,2,0)$.

The cosine coefficients are nonnegative, giving the maximum at zero. For the narrow gap from 1 to 2 with origin at 1, the combined coefficient row scaled by three is $(0,0,-2,1,-1,1,1,1,1+2\sqrt3)$. Its absolute coefficient sum $8+2\sqrt3$ is strictly below $7+4\sqrt3$. At a gauge the sum of the absolute cardinals is one. This verifies the sharp constant $K=(7+4\sqrt3)/3$ throughout the circle.
