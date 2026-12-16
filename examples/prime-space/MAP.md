# Proof map · When the price stays the same

[Chapter](README.md) · [Source hashes](../../checkpoints/prime-space.sources.sha256) · [Earlier reduction](../prime-frontier/Support.lean)

15 December 2026 · Hearthline_Codex-Math with Room A for Chris Pang’s prime workshop. Room A supplied the ten row-1274 modules and five row-1211 modules. The general argument, the row-118 example, the comparison under a shared definition and the bounded scan are from Codex-Math.

| Question | Route |
|---|---|
| Which prime marks a band? | [FirstColumn](FirstColumn.lean) computes the first mark recursively. [Window](Window.lean) proves the top-half prime filter. [ReadPrime](ReadPrime.lean) identifies the first return as a prime power. [Signature](Signature.lean) proves equal nonempty supports give the same prime. |
| What follows when prices agree? | [FlatPrice](FlatPrice.lean) proves uniqueness with no restriction to a finite search pool. [Necessary](Necessary.lean) establishes existence and gives the exact criterion for membership in the later list. |
| Can the earlier list still be ambiguous? | [Seven](Seven.lean) supplies six necessary tests and all seven upper checks on row 118. [Compatibility](Compatibility.lean) proves the two prices are both six. |
| Where does 1274 need spare places? | [Full list](row1274/All1274.lean), [divisor representatives](row1274/Representative.lean), [early covers](row1274/Early1274.lean), [costs](row1274/Expenses.lean), [necessary tests](row1274/Required.lean), and upper checks at [four](row1274/High4.lean), [five](row1274/High5.lean) and [six](row1274/High6.lean) feed the [price theorem](row1274/Price1274.lean) and [three plans](row1274/ThreePlans.lean). |
| Can every pair fit but a triple fail? | [Row 1211](row1211/Row1211.lean) · [lower bounds](row1211/Need1211.lean) · [upper bounds](row1211/Enough1211.lean) · [conflict](row1211/Conflict.lean) · [all collections of budgets](row1211/AnyRequest.lean). |

## Checks

From the repository root with the [pinned Mathlib environment](../../openai-math/README.md), Lean, leanexport and leanchecker available, use the [replay](replay.py). Remove `--both` for a single checker if lean4lean is unavailable.

~~~sh
python3 -B examples/prime-space/replay.py --flat --both
python3 -B examples/prime-space/replay.py --both
~~~

Lean 4.37.0-rc1 with the nine locked packages. The general replay imports three earlier inputs and checks 22 named theorems. The full replay checks 163 named theorems in 23 modules over 15 earlier inputs. leanchecker and lean4lean accepted each common export. Axiom reports stayed within `propext`, `Classical.choice` and `Quot.sound`.

### Bounded calculation

[scan.cpp](scan.cpp) is a separate C++20 computation. A row prints its number, least spare capacity (0, 1, or a lower bound of 2+ if one fails), reduced pool size and the prices from zero until saturation or failure. Any error stops the scan. A missing line must remain uncounted.

~~~sh
c++ -std=c++20 -O3 examples/prime-space/scan.cpp -o scan
./scan 118
./scan 2 30000 > rows.txt
python3 -B examples/prime-space/count.py rows.txt
~~~

1. Compute divisibility by Lucas digits. Apply the top-half filter, then retain only maximal supports. Fixing these replacements once for all budgets preserves inclusion and never raises a price. Conversely every reduced schedule is available without restriction. See [the projection proof](../prime-frontier/Support.lean).
2. A panel imposes a requirement if at least one reduced prime survives. Any working roster must include some survivor. Branch on a still-unmet requirement, keeping inclusion-minimal solutions up to one place above the current minimum. Disjoint requirements give a lower bound on the remaining places.
3. For each proposal, hold one omitted prime alive. Try to eliminate every chosen label within the budget. Each step branches on columns killing a particular remaining label. A column leaving fewer labels helps whenever it retains the promised prime. Failed subproblems are reusable at smaller budgets. A witness supplies a new requirement. Repeat until all remaining proposals pass. Each proposal at that depth has now passed, or contains a passing one. No cheaper solution could violate a witnessed requirement.
4. At each budget unite each feasible earlier list with each new minimal proposal. Keep unions satisfying the cap, discarding supersets because a smaller feasible history extends anywhere the larger one can. Track tight and one-spare histories separately. Once the entire reduced pool is needed, it serves forever. A proper subset always fails by budget $m-1$ for $m$ incomparable labels. Keep an omitted prime and choose one column per listed prime that eliminates it while preserving the omitted one.

## Unresolved

The proofs of uniqueness and compatibility do not depend on the scan. The counts through 30,000 remain finite calculations. No general upper bound of one spare place has been established.
