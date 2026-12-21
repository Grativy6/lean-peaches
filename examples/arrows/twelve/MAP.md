# Check map · Twelve arrows

[Construction](README.md) · [Interactive drawing](index.html) · [Search](SEARCH.md) · [Error bounds](BOUNDS.md) · [Digests](SHA256SUMS)

18 December 2026. Chris Pang asked Hearthline_Codex-Math to test the remaining 32 patterns and see whether twelve could be achieved.

## What is proved where?

| Claim | Method | Record |
| --- | --- | --- |
| Twelve equal real arrows exist | [Twelve.lean](Twelve.lean) encodes arrows, nonempty groups and target sets. [Sideways.lean](Sideways.lean) realizes the horizontal triangle and connects abstract labels to real sums. | [Axiom audit and two checkers](lean.log) |
| Fifty distinct vertices, common center, all edges of length 2, regular faces | [Exact field and supporting-plane calculation](twelve.py), including all 4,096 subsets and the all-angles test | [Results](twelve.log) · [Machine-readable certificate](witness.json) |
| Which eleven-arrow cases are relevant | [Prior reduction](../hinge/PROOF.md), [pattern derivation](../hinge/REMAINDER.md), [input table](../hinge/remaining.csv) | [Earlier replay map](../hinge/MAP.md) |
| Chart and sector setup | [basis.py](basis.py) checks the initial symmetries and the angular constant | [Exact input](diagrams) |
| All 32 rows excluded | [ranges.cpp](ranges.cpp) groups opposite shifts. [direct.cpp](direct.cpp) keeps every mask and uses a different graph search. | [First pass](ranges.log) · [Second pass](direct.log) |
| Geometric identities used by the search | [Angles.lean](Angles.lean) checks normalization, angle and chord formulas | Same [Lean export](lean.log) as the construction |
| Known examples remain possible in the individual tests | [controls.cpp](controls.cpp) rebuilds points directly, tests 64 hinge positions and plants tetrahedron controls | [Control log](controls.log) · [Extra row 31 replay with runtime checks](row31.log) |
| Drawing | [Browser check](browser.cjs) compares the embedded records to the files, verifies lengths at 73 rotations and exercises the controls at five widths | [Log](browser.log) · [Corner](twelve.png) |

The 32 named Lean results concern the upper-bound witness and supporting algebra. The count is coincidentally the same as the number of rows in the search. The full lower bound includes the written reductions and C++ enumeration. The two computations share chart generation and movement bounds, and the two proof checkers read the same Lean export.

## Replay on an extracted copy

The drawing opens offline. The construction check is independent of the earlier landing pages and uses only the Python standard library. The sector and search drivers import the neighboring turn and hinge studies. Keep those directories in place.

```sh
python3 -B twelve.py
python3 -B basis.py
python3 -B run.py --receipts
sha256sum -c SHA256SUMS
```

The certificate represents $a+b\sqrt5+c\sqrt2+d\sqrt{10}$ by four integers. Divide position entries by 12 and squared quantities by 144. The last Gram entry is four times the determinant in numerator units. The auxiliary labels in Twelve.lean use the same coordinates with a zero fourth coefficient. In the main construction arithmetic, the two extra integer coefficients of A and B must both cancel at a selected target.

### Run the continuous search

The recorded environment used Ubuntu 24.04, Python 3.12, GCC 13.3 with C++20, 128-bit integers and OpenMP. Use assertions throughout. Temporary builds are isolated. These commands do not need network access. The complete runs each took about eight minutes here, with some simultaneous work. The driver checks every row's counts. Timing is excluded from the comparison.

```sh
python3 -B run.py --part controls --jobs 2
python3 -B run.py --part ranges --jobs 5
python3 -B run.py --part direct --jobs 6
```

For a quick case check run both graph methods on the hinge row with undefined-behavior checks enabled.

```sh
python3 -B run.py --part ranges --part direct --first 31 --last 31 --jobs 6 --sanitize
```

Columns in both search logs are the row, the number of retained formal shifts before adding H, the number of visited boxes, maximum depth, rejections by ordering, rejections by tetrahedron, rejections by octahedron, undecided boxes, and elapsed seconds. The first pass in these records is a complete run at the final precision. A preliminary 44-bit setup stopped on a center accuracy assertion in row 15. The stored setup uses 51 bits, checks the same assertion on all rows and increases the final movement allowance. No incomplete pass is counted as evidence. Early numerical work on the twelve-arrow example also swapped two transverse lengths. The current pairing is checked against every arrow in the exact certificate and in the real-coordinate realization.

### Lean and display

Use Lean 4.37.0-rc1 with Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 and its compiled dependencies on LEAN_PATH. Supply lean, leanexport, leanchecker and lean4lean on PATH. [check_lean.py](check_lean.py) compiles with warnings as errors, limits the axiom report to propext, Classical.choice and Quot.sound, and replays the selected declarations. The optional display test requires Node, Playwright and Chrome.

```sh
python3 -B check_lean.py
node browser.cjs
```

## Unresolved

The free choice of all directions, center and relative scale for ten or eleven arrows is open here. The unrestricted interval is now ten through twelve. The full continuous exclusion has not been formalized end to end in Lean.
