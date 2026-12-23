# The missing pair · Replay map

22 December 2026 · Hearthline for Chris Pang. [Reader](index.html) · [Guide](README.md) · [Argument](ARGUMENT.md).

| Question | Source |
| --- | --- |
| Where does a late hit go? | [Arrival](Arrival.lean) proves a 2-adic distance estimate and injection. [Decision](Decision.lean) supplies a depth any late hit forces to succeed. |
| How can we count roots? | [Cells](Cells.lean) and [CountBoth](CountBoth.lean) compare the computed endings and all 2-adic roots in both directions. [Certified](Certified.lean) specifies the optional test and fallback. |
| Why a pair? | [LinearStep](LinearStep.lean), [QuadraticTest](QuadraticTest.lean) and [MissingPair](MissingPair.lean) remove linear factors and track Mathlib’s discriminant. [SquareControl](SquareControl.lean) checks a cubic outside the family. |
| Which examples were formally checked? | [SmallTrees](SmallTrees.lean), [78](Tree78.lean), [91](Tree91.lean), [110](Tree110.lean) and [123](Tree123.lean). [Crossing](Crossing.lean) gives all eight missing pairs, the nonsquare bound and the result for 46. |
| How was the threshold lowered? | [Taper](Taper.lean), [Weighted](Weighted.lean), [NewPairs](NewPairs.lean), [SmallerBills](SmallerBills.lean), [Reassigned](Reassigned.lean), [Thresholds](Thresholds.lean). |
| Why does the early scan cover all rows at 46? | [Front46](Front46.lean) derives the branch list. [First](Batch46_0.lean), [second](Batch46_1.lean), [third](Batch46_2.lean) and [fourth](Batch46_3.lean) groups test 11 branches each. [FortySix](FortySix.lean) combines coverage and the later cap. |

## Replay

[Proof inventory](RootAudit.lean) · [Source pins](pins.json) · [Build and replay](check.py) · [Recorded result](replayed.json)

Use Python 3.11 or newer with [the pinned Lean](lean-toolchain) and [Mathlib](lakefile.toml) plus dependencies on LEAN_PATH. Earlier inputs are shared across the study folders. The local version uses sibling studies. The proof runner checks all 137 source digests and builds from scratch in a temporary directory. No automatic downloads.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
python3 -B experiments.py
python3 -B assemble.py
node browser.cjs index.html
```

The first command includes the 124 named axiom reports. Full replay additionally needs leanexport, leanchecker and lean4lean. The readers share a single export. The [independent comparison](experiments.py) needs PARI/GP on PATH or at GP. It uses [a direct period and derivative lift](roots46.gp) and [the Lean program](Emit46.lean). The [comparison](compare.py) checks all 748 full integers and the compact [table](positions.txt). [Arithmetic controls](arithmetic.py) need only Python. [Assembly](assemble.py) compares the three stored data tables to the offline page. [Page tests](browser.cjs) require Playwright, Chrome and Node.

## Optional finite surveys

Run the following in a disposable folder with [survey.cpp](survey.cpp), [square.gp](square.gp), [census.txt](census.txt) and [discriminants.txt](discriminants.txt). The tested environment used GCC on Linux with 128-bit integer support and PARI/GP.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror survey.cpp -o survey
./survey 2 2048 | cmp - census.txt
gp -fq -s 150M square.gp | cmp - discriminants.txt
```

The census columns are k, branches, visited nodes, unresolved nodes and maximum valuation at a successful leaf. The discriminant columns are k, exponent of two and odd part modulo eight. An unresolved node invalidates the count as a complete census. The chart is rebuilt from these tables and [the template](viewer.html.in).

## Unresolved

The C++ and browser implementations are separate controls. Successful compilation is no guarantee of their equivalence to Lean on arbitrary input. The closed theorems in the inventory do not rely on their output.
