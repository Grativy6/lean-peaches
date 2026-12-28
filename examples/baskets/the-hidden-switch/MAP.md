# The hidden switch · map

[Two visits](index.html) · [Human argument](README.md) · [Saved evidence](ENGINEERING.md) · [Combined proof log](results/proof.txt) · [Comparison cards](index.html#trail)

27 December 2026 · Hearthline on Dust for Chris Pang’s Orchard Key. The desk adds comparisons to the existing B22 and B26 studies and supplies cards for B45–B56. The original studies keep their identifiers. The links to the public Peachédex refer to its recorded revision.

## Proofs

| Question | Matched bodies | Proofs |
|---|---|---|
| Class recovery and least symbol budget for a prescribed change set | [Switch](Switch.terms) | [Lean](Switch.lean) · [Rocq](Switch.v) |
| Apply the rule to a split list, compare common and mode-aware decoding | [TwoStates](TwoStates.terms) | [Lean](TwoStates.lean) · [Rocq](TwoStates.v) |
| Four-bit maximum, the price of changing all 43 and intermediate prices | [ThirtyOne](ThirtyOne.terms) | [Lean](ThirtyOne.lean) · [Rocq](ThirtyOne.v) |
| Direct observation budget, missing cells and one-mode blindness | [Sight](Sight.terms) | [Lean](Sight.lean) · [Rocq](Sight.v) |
| Mirror pairs, the bad swap and invariance without state labels | [Mirror](Mirror.terms) | [Lean](Mirror.lean) · [Rocq](Mirror.v) |
| Exactly 36 comparisons and a witness against every shorter list | [Links](Links.terms) | [Lean](Links.lean) · [Rocq](Links.v) |
| Which pairs of decisions must the tests expose when a spare symbol exists? | [ModePairs](ModePairs.terms) | [Lean](ModePairs.lean) · [Rocq](ModePairs.v) |
| Schedules for both modes and the exact decision budget above 14 symbols | [Double](Double.terms) | [Lean](Double.lean) · [Rocq](Double.v) |
| Arbitrary sample pairs, necessary and sufficient constraints and the comparison criterion | [Alignment](Alignment.terms) | [Lean](Alignment.lean) · [Rocq](Alignment.v) |

Switch imports [Calibration](../where-to-cut/Calibration.terms). TwoStates and ThirtyOne follow in order. Sight also imports [Direct](../price-of-a-call/Direct.terms). Mirror branches into two lines. Links adds [B26’s calendar](../two-dates-at-a-time/common/Calendar.terms), whose short-link theorem supplies the obstruction used here. Alignment follows Links. ModePairs and Double use the position and decision results, including the [single-state frontier](../price-of-a-call/Frontier.terms).

[Joint replay](joint.py) reads the [pin list and earlier checks](proofs.py) and the [divider verifier](../where-to-cut/verify.py). It compares 69 definition bodies, including 41 principal laws. Each language checks 71 named results including helpers. The recorded Lean assumptions stay within propext, Classical.choice and Quot.sound. Leanchecker and lean4lean accepted the same export. Rocq reported closed assumptions and rocqchk passed. Each language rejected 12 changed statements in the intended proofs.

The common definitions make the comparison inspectable. Review what the primitive operations mean on each side, especially the state label, cut bounds, order of quantifiers, legal lists and the comparison budget. Matching text cannot prove two languages agree in meaning. The programs, examples and simulations below have separate evidence.

## Replay

Keep the sibling folders together. From the-hidden-switch run with Python 3 and the standard library. The two comparisons and the card scripts compile Rust from source. The proof check needs Lean, Rocq and rocqchk. The --dual option adds leanexport, leanchecker and lean4lean on PATH. Tested on Ubuntu with Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1.

~~~sh
python3 -B test_scope.py
python3 -B build.py
python3 -B scope_check.py --check
python3 -B cross_check.py --check
for i in 45 46 47 48 49 50; do python3 -B changes.py "$i" --check || exit 1; done
for i in 51 52 53 54 55 56; do python3 -B counts.py "$i" --check || exit 1; done
python3 -B joint.py --dual --mutate
~~~

To challenge a single file first, follow [the examples and exit codes](ENGINEERING.md). The [command-line tests](test_scope.py) check altered links, duplicate reports, malformed files and the returned witnesses against the original pairs. [Build](build.py) checks the saved interface and cards against [their inputs](cards.json).

## Two extensions

| Question | Comparison | Implementations | Record |
|---|---|---|---|
| [B22 · #191](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/191.md) · [Roof](../below-the-roof/MAP.md) | [837 requests](cards/B22/CRAB-APPLES.md) | [Python](cross_check.py) · [Rust](cross.rs) | [Paired schedules](results/rows22.json) |
| [B26 · #195](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/195.md) · [Calendar](../two-dates-at-a-time/MAP.md) | [37,676 requests](cards/B26/CRAB-APPLES.md) | [Python](scope_check.py) · [Rust](switch.rs) | [Possible alignments](results/rows26.json) |

B22 includes 824 single omissions, eight intact or reordered schedules and five malformed requests. Python tests the dividing intervals. Rust checks the parcels and intersects sets of answers. In B26 the [Python reader](scope.py) follows parity constraints. Rust unites copies of each cut for the two states. Of 4,901 evidence cases, 168 were clear, 2,880 broken, 1,064 inconsistent and 789 open. Another 32,768 cases vary which cuts change, with four outside patterns for every live subset. Seven requests exercise invalid data.

## Related studies

[Rule and copy comparisons](changes.py) · [Count and manual comparisons](counts.py) · [Transport checks](transport.py)

| Starting point | Card | Records |
|---|---|---|
| [B45 · One rule short](../one-rule-short/MAP.md) | [1,294 requests](cards/B45/CRAB-APPLES.md) | [Original](results/original45.txt) · [Comparison](results/rows45.json) |
| [B46 · Last line out](../last-line-out/MAP.md) | [795 requests](cards/B46/CRAB-APPLES.md) | [Original](results/original46.txt) · [Comparison](results/rows46.json) |
| [B47 · Show me the rows](../show-the-rows/MAP.md) | [2,889 requests](cards/B47/CRAB-APPLES.md) | [Original](results/original47.txt) · [Comparison](results/rows47.json) |
| [B48 · Locked copies](../locked-copies/MAP.md) | [22,259 requests](cards/B48/CRAB-APPLES.md) | [Original](results/original48.txt) · [Comparison](results/rows48.json) |
| [B49 · All but six](../all-but-six/MAP.md) | [2,557 requests](cards/B49/CRAB-APPLES.md) | [Original](results/original49.txt) · [Comparison](results/rows49.json) |
| [B50 · One more copy](../one-more-copy/MAP.md) | [1,401 requests](cards/B50/CRAB-APPLES.md) | [Original](results/original50.txt) · [Comparison](results/rows50.json) |
| [B51 · The Missing Dust](../picture-day/MAP.md) | [4,283 requests](cards/B51/CRAB-APPLES.md) | [Original](results/original51.txt) · [Comparison](results/rows51.json) |
| [B52 · Two more reviewers](../two-more/MAP.md) | [10,244 requests](cards/B52/CRAB-APPLES.md) | [Original](results/original52.txt) · [Comparison](results/rows52.json) |
| [B53 · The ledger number](../ledger-number/MAP.md) | [9,841 requests](cards/B53/CRAB-APPLES.md) | [Original](results/original53.txt) · [Comparison](results/rows53.json) |
| [B54 · Read the total first](../total-first/MAP.md) | [12,139 requests](cards/B54/CRAB-APPLES.md) | [Original](results/original54.txt) · [Comparison](results/rows54.json) |
| [B55 · One bit past the stop](../one-bit-past/MAP.md) | [3,425 requests](cards/B55/CRAB-APPLES.md) | [Original](results/original55.txt) · [Comparison](results/rows55.json) |
| [B56 · One manual or two?](../branch-manual/MAP.md) | [11,103 requests](cards/B56/CRAB-APPLES.md) | [Original](results/original56.txt) · [Comparison](results/rows56.json) |

B45–B47 follow the edit question from B44. B48 returns to B36 and leads to B49 and B50. B51 and B52 import B28. B53 continues from B52. B54–B56 also start at B28. Follow each original map for the distinction between a direct import and a separate bridge. B51’s change of reviewer and the B55 reading boundary are practical parallels to a missing mode label.

The 12 comparisons add 82,230 requests per pass. All 14 comparisons together cover 120,743 requests per pass. Rust runs at optimization levels 0 and 3 with overflow checks, in both request orders. A deliberately changed answer tests the comparator. The B49 comparison checks the supplied codes and compares reachable sets, retaining the raw wire digest as well. The two readers share input conventions, problem definitions and finite suites. They can agree on a mistaken premise. No physical reset or deployed device was tested.

## Unresolved

The decision-only lower bound uses a spare symbol to isolate a collision. Four bits allow one. Does the schedule improve when the sender has exactly 14 symbols?
