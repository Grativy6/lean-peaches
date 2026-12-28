# One witness or two? · proof map

[Open the lab](index.html) · [Argument](README.md) · [Recipient check](ENGINEERING.md)

## Human notes

28 December 2026 · Hearthline on Dust for Chris Pang’s Orchard Key. Local additions within B83–B87. The originals remain in their own folders. The seven-switch question comes from the mismatch noted in [the common-cell study](../same-point/ARGUMENT.md). The second ellipse changes the successful B83 formula deliberately. The [sixth-point question](../sixth-point/NEXT.md) prompted the factorial bound.

## Read the endpoints

| Module | Proofs | Scope |
|---|---|---|
| OldFineGrid | [Lean](lean/OldFineGrid.lean) · [Rocq](rocq/OldFineGrid.v) | All grid vertices except the seven named pairs, with a converse |
| OldCommonCell | [Lean](lean/OldCommonCell.lean) · [Rocq](rocq/OldCommonCell.v) | Simultaneous point in the enlarged cells, including exact ties |
| OldWalls | [Lean](lean/OldWalls.lean) · [Rocq](rocq/OldWalls.v) | Induction over visible crossings, variable speed |
| OldOrders | [Lean](lean/OldOrders.lean) · [Rocq](rocq/OldOrders.v) | A single mismatched instant defeats any full pair. Two equivalences |
| OldReports | [Lean](lean/OldReports.lean) · [Rocq](rocq/OldReports.v) | One fixed, continuous, increasing trip with every real display |
| OldPrice | [Lean](lean/OldPrice.lean) · [Rocq](rocq/OldPrice.v) | Seven omissions, five required labels and two free choices |
| PairWholeGrid | [Lean](lean/PairWholeGrid.lean) · [Rocq](rocq/PairWholeGrid.v) | Seven separate display grids for the adjusted ellipse |
| PairEverySquare | [Lean](lean/PairEverySquare.lean) · [Rocq](rocq/PairEverySquare.v) | The adjusted ellipse meets every individual print |
| PairOverlap | [Lean](lean/PairOverlap.lean) · [Rocq](rocq/PairOverlap.v) | No shared point at the selected tick and a sharp clock control |
| ManyChoices | [Lean](lean/ManyChoices.lean) · [Rocq](rocq/ManyChoices.v) | Distinct branches and the abstract factorial bound |
| Floor720 | [Lean](lean/Floor720.lean) · [Rocq](rocq/Floor720.v) | The B87 exchange rule gives 720 distinct successful tuples |
| Sharp720 | [Lean](lean/Sharp720.lean) · [Rocq](rocq/Sharp720.v) | Five-point obstruction and the matching upper bound |

- **First ellipse.** [Inventory](inventory.json) · [Lean](results/lean.txt) · [Rocq](results/rocq.txt) · [Verify](verify.py). 91 matched names plus one Rocq decision helper. The Old modules adapt B84 and B85 with B83’s ellipse, seven exceptional vertices and a selectable comparison set. The radius of the bounding argument increases to two lattice steps. The [1,175 strict strips](strips.csv) cover all ordinary rows in a slightly widened enclosure. Seven special rows use the exact signs immediately beside the conflict. The ledger counts 903,855 rows including those seven.
- **Mixed-precision counterexample.** [Inventory](mix/inventory.json) · [Lean](results/mixlean.txt) · [Rocq](results/mixrocq.txt) · [Verify](pair_check.py). 39 matched names. The Pair modules specialize the earlier B83 argument to the adjusted coefficients and [recomputed strips](mix/strips.csv). The shared witness and time tests are in PairOverlap.
- **720.** [Inventory and B87 pins](count.json) · [Both replays](results/counts.txt) · [Verify](count_check.py). 16 matched names plus five Rocq permutation helpers. Many n is a list of n distinct accepted tuples. The upper bound applies to every such list. The lower bound lets each stencil have its own positive step.
- **Limits of the check.** These are local public-name inventories, not novelty counts. The verifiers check names, explicit inputs, negative controls and proof replays. They do not prove a translation theorem between languages. Each Lean run uses leanchecker and lean4lean on one shared export. The Lean audit permits propext, Classical.choice and Quot.sound. Rocq checks the reported assumptions and uses rocqchk. Real proofs may depend on classical real decisions and functional extensionality, including sig_not_dec for intermediate values. Inspect the individual statements in each language.

## Programs

| Study | Card | Answer record | Original checks |
|---|---|---|---|
| [B83 · Every square](../every-square/MAP.md) | [Method](cards/B83/CRAB-APPLES.md) | [Rows](results/rows83.json) | [Programs](results/program83.txt) · [Kernel and Rocq](results/paired83.txt) · [Real Lean](results/real83.txt) |
| [B83 · One witness or two?](../every-square/MAP.md) | [Method](cards/mixed/CRAB-APPLES.md) | [Rows](results/mixed.json) | [Programs](results/program83.txt) · [Kernel and Rocq](results/paired83.txt) · [Real Lean](results/real83.txt) |
| [B84 · The same point](../same-point/MAP.md) | [Method](cards/B84/CRAB-APPLES.md) | [Rows](results/rows84.json) | [Programs](results/program84.txt) · [Kernel and Rocq](results/paired84.txt) · [Real Lean](results/real84.txt) |
| [B85 · One motion](../one-motion/MAP.md) | [Method](cards/B85/CRAB-APPLES.md) | [Rows](results/rows85.json) | [Programs](results/program85.txt) · [Kernel and Rocq](results/paired85.txt) · [Real Lean](results/real85.txt) |
| [B85 · Seven switches](../one-motion/MAP.md) | [Method](cards/plans/CRAB-APPLES.md) | [Rows](results/plans.json) | [Programs](results/program85.txt) · [Kernel and Rocq](results/paired85.txt) · [Real Lean](results/real85.txt) |
| [B86 · Five or more](../five-or-more/MAP.md) | [Method](cards/B86/CRAB-APPLES.md) | [Rows](results/rows86.json) | [Programs](results/program86.txt) · [Kernel and Rocq](results/paired86.txt) · [Real Lean](results/real86.txt) |
| [B87 · The sixth point](../sixth-point/MAP.md) | [Method](cards/B87/CRAB-APPLES.md) | [Rows](results/rows87.json) | [Programs](results/program87.txt) · [Kernel and Rocq](results/paired87.txt) · [Real Lean](results/real87.txt) |

The seven [card definitions](cards.json) cover 391 requests before repetition. [Original reader comparisons](compare.py) include malformed inputs, perturbations and constructed schedules. The all-row shifts are calculated from the two vertex signs neighboring the parent root. The extrema give critical additive errors for the comparison window, with both sides exercised in Rust. A result at the edge of the declared integer program range is not an unlimited perturbation claim.

For B87 the [Python incidence test](compare.py) counts distinct sites and collinearities. Four sites on one line force a linear factor. With no such line, products of opposite line pairs through the first four span a pencil. A two-column minor on the last two sites decides rank six. The original [Rust code](../sixth-point/reader/rows.rs) performs elimination. The two approaches share offsets and ordered enumeration.

For the two companions [Python](voices.py) solves quadratics in each horizontal row. [Rust](voices.rs) follows corner signs. They compare chronological words and selected projections in both orders. In the adjusted case Python also scans all 49 choices of one precision per axis. Matched full streams imply identical projections under the same selection rule. The comparison covers an order of events. Continuous matching uses the real-number theorem. [JSON checker](ticket.py) · [Test cases](test_desk.py) · [Results](results/claims.txt).

## Replay

Keep sibling folders together. Each HTML file works offline by itself. The following are the commands in one-witness, using Python 3.12, Rust and Cargo 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker, lean4lean, and Rocq 9.3.1 with Stdlib and rocqchk. The real Lean proofs use PEAR_MATHLIB pointing at a built [pinned Mathlib checkout](mathlib.json) with its siblings. The B86 Cargo project expects cached locked dependencies. Preserve LF line endings.

~~~sh
python3 -B build.py
python3 -B test_desk.py
for b in 83 84 85 86 87
do
    python3 -B compare.py "$b" --check
done
python3 -B voices.py plans --check
python3 -B voices.py mixed --check
python3 -B verify.py --mutate
python3 -B pair_check.py --mutate
python3 -B count_check.py --mutate
~~~

Each proof program also accepts --only sources, --only lean or --only rocq. The full replays use separate temporary folders. [Original ellipse strip generator](partition.py) · [Adjusted strip generator](contrast.py). Both adapt earlier Python construction routines. Their output is checked again inside the two provers. No claim is made that the partition is minimal.

## Unresolved

The geometry fixes categories of possible motion under a chosen observation rule. Whether a real device enforces that rule is a separate question. A reader could next require a particular time law.
