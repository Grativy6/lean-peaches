# Check map · Eleven arrows and a hinge

[What worked](README.md) · [Play with the swing](index.html) · [What remains](REMAINDER.md) · [Digests](SHA256SUMS)

18 December 2026 · Chris Pang and Hearthline_Codex-Math tested all five extra arrows together, preserving the six-arrow starting frame.

## Results and their limits

| Claim | Method | Receipt |
| --- | --- | --- |
| Four solids on eleven equal arrows | Exact group construction and interval sign checks in [hinge.py](hinge.py) | [46 masks, 332 crossings](hinge.log) |
| Swing and descent identities | [FiveExtras.lean](FiveExtras.lean), [Eleven.lean](Eleven.lean) | [20 named results](lean.log) accepted by the Lean kernel and lean4lean |
| Interactive view | [Chrome test](browser.cjs) verifies every displayed group, 84 edges and 73 angles. It separately tests all 2,048 groups at all 332 numerical crossings | [Run](browser.log) |
| [I must remain aligned](PROOF.md) | [Chord controls](chords.py), [mask supports](support.py), [outside orientation case](OUTSIDE.md), [row enumeration](outside.py), [metric test](metric.py) | [Chords](chords.log) · [Cases](other.log) |
| Three independent I masks fail | [Covers](gen.py), [tables](gen2.py), [linear and quadratic tests](formal.cpp), [extra cancellations](relation.cpp), [last rows](final_rows.py) | [Fourteen primes](formal.log) · [Further relations](other.log) |
| [O needs at least four masks](FACES.md) | [Triangles](faces.py), [four independent rows](rank4.cpp), [rank check](rank_one.py), [interval solver](arc.cpp), [squares](square.py), [pairs of edges](edges.py), [diameters](diameter.py) | [Face run](faces.log) · [Opposite pairs](diameter.log) |
| [T needs at least three masks](TETRA.md) | [Tetrahedron masks and positions](tetra.py) and the four-row test | [Both partitions](faces.log) |
| 32 choices of overlap and h length, before requiring O and T | [Remaining patterns](REMAINDER.md) and [generator](remaining.py) | [CSV](remaining.csv) |

The Lean export covers the algebra, including the norm descent in the integer coefficient representation, the hinge shifts, equal lengths and circle identities. The explicit last-two-arrow construction uses both the algebraic identities and strict sign tests. The all-case restrictions use written arguments and executable searches. No full Lean theorem excludes eleven. The diagrams and angle labels are numerical illustrations.

In the course of checking the work, an early transcription of three opposite-face masks had an extra bit. The current checker evaluates each listed subset and verifies the opposite masks are complements. The interval solver's summary printout also originally read beyond the counters. The corrected run uses bounds checking. A rank check explicitly retains ambiguous reductions with isotropic normals. The final logs use the corrected checks.

## Quick replay

Unpack all directories together. Work from this study directory with Python 3.12 and assertions enabled. The new construction and interval calculation use only the standard library. The small controls and remaining-pattern generator use code from the adjacent [turn study](../turn/MAP.md). They count two different things. There are 32 actual opposed pairs $h,-h$ before symmetry, and independently 32 length and overlap patterns after symmetry and length constraints.

```sh
python3 -B hinge.py
python3 -B chords.py
python3 -B remaining.py
sha256sum -c SHA256SUMS
```

The optional diagram test needs Node with Playwright and Chrome. The live drawing itself opens offline without a server or packages.

```sh
node browser.cjs
```

## Longer replay

The finite searches used Ubuntu 24.04, GNU C++17 with OpenMP, Python 3.12.3 and NumPy 2.5.4. Keep the earlier studies next to this folder. The rotation census is a dependency and can be checked separately. The following commands generate the intermediate tables and executables in temporary directories. Use the top-level drivers, not the individual helpers, in the original folder.

```sh
python3 -B ../turn/tally.py
python3 -B ../turn/replay.py
python3 -B -u run.py --part cases --part other --jobs 2
python3 -B -u run.py --part formal --jobs 4
python3 -B -u diameter.py
python3 -B -u face_replay.py
```

The last two programs use the same equations as the main reduction with additional hypotheses. The 76 continuous parameter tables are generated as `set2` by [gen2.py](gen2.py). They retain redundant descriptions. [remaining.csv](remaining.csv) is the more economical place to reopen the search. To reconstruct a pattern, pick $h\in H$ at the indicated squared length, enforce the two mask sums $h,-h$ and use the three disjoint blocks described in [the remainder](REMAINDER.md).

For the [formal replay](check_lean.py) use Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, with compiled dependencies on LEAN_PATH. The binaries lean, leanexport, leanchecker and lean4lean must be on PATH. Both checkers use one exported proof. The allowed axiom list is propext, Classical.choice and Quot.sound.

```sh
python3 -B check_lean.py
```

## Unresolved

The [next study](../twelve/SEARCH.md) excludes all 32 patterns in this fixed frame. It leaves the [unrestricted problem](../README.md#unresolved) open.
