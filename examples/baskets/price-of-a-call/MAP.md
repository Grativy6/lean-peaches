# The price of a call · map

[Grid](index.html) · [Walkthrough](README.md) · [Engineering](ENGINEERING.md) · [Comparison card](cards/B22/CRAB-APPLES.md) · [Combined replay](results/proof.txt)

27 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. A B22 companion plus new comparisons for B36 through B44 in the established Peachédex. B101 remains the cap. The hardware application is a proposal.

## What was proved

| Concern | Matched bodies | Proofs |
|---|---|---|
| Unasked bits, disjoint possible answers, the charging inequality | [Columns](Columns.terms) | [Lean](Columns.lean) · [Rocq](Columns.v) |
| Which schedules detect all bad position marks? | [Omissions](Omissions.terms) | [Lean](Omissions.lean) · [Rocq](Omissions.v) |
| Every outside position costs at least two in seven tests | [Edges](Edges.terms) | [Lean](Edges.lean) · [Rocq](Edges.v) |
| Both lower bounds for all test budgets | [Bill](Bill.terms) | [Lean](Bill.lean) · [Rocq](Bill.v) |
| The two concrete schedules and exact joint budget | [Frontier](Frontier.terms) | [Lean](Frontier.lean) · [Rocq](Frontier.v) |
| The distinct observation model for a directly visible mark | [Direct](Direct.terms) | [Lean](Direct.lean) · [Rocq](Direct.v) |

The six modules import in this order. Columns begins at [Calibration](../where-to-cut/Calibration.lean) in the Divider Bench. The earlier [seven-flag result](../one-step-away/Seven.terms) gives 15 rows per parcel. [Interval](../where-to-cut/Interval.terms) supplies the realizable answer patterns. [Position](../where-to-cut/Position.terms) gives the required position distinctions. [Panel](../where-to-cut/Panel.terms) supplies the two-transition argument. The invoice timing studies below are related examples with their own formal sources.

Each system checked 43 named results including helpers. Thirty shared bodies include 24 principal laws. ExactPriceLaw combines necessity and sufficiency in terms of list and call budgets. MissLaw works even when the faulty stamp is confined to the optimal number of marks. DirectLaw gives 43 fixed mark readings at length 42. Cost comparisons for nonnegative setup fees follow by arithmetic. The tests assume correct reference decisions and do not certify physical equipment.

Lean dependencies stayed within propext, Classical.choice and Quot.sound. The two Lean readers accepted the same export. Rocq reported closed assumptions and rocqchk passed. Both languages rejected nine altered statements inside the intended proofs. Matched text does not independently establish semantic equivalence of primitives. Read paid, box, Detect, FitsCalls, reliable, recorded and readsEnough when reviewing the translation.

## Replay

Run inside the price-of-a-call folder, retaining the sibling studies. Tested on Ubuntu with Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1. Python and Rust use standard libraries. For the two additional Lean readers, put leanexport, leanchecker and lean4lean on PATH. Omit --dual if those readers are unavailable. Builds use temporary folders.

~~~sh
python3 -B proofs.py --dual --mutate
python3 -B measure.py --check
python3 -B test_sheets.py
python3 -B build.py
for i in 36 37 38 39 40 41 42 43 44
do
  python3 -B timing.py "$i" --check || exit 1
done
~~~

[Measure](measure.py) compares 599 schedule queries, including all single-call deletions and subsets of whole lists, then 824 calls to the existing Rust port. The [reference reader](reader.py) and [Rust coverage reader](columns.rs) share the same plans. [Replay](replay.py) uses a separate sheet and data-only decoder. [Patterns and controls](results/rows22.json) include all 206 omissions. The two optimization levels and input orders check reproducibility of the same sources.

## The review-order branch

[The timing exercise](index.html#delay) uses B36 and B43. [Nine additional comparisons](timing.py) total 89,345 query rows per pass. One question asks whether a witness was available at its owner’s turn. Another asks whether two sheets accept the same histories. A count alone cannot identify a reason or recover its timing.

| Source | Additional comparison | Earlier kit replay |
|---|---|---|
| [B36](../in-time/MAP.md) · [#205](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/205.md) | [3,053 requests](cards/B36/CRAB-APPLES.md) | [Log](results/original36.txt) |
| [B37](../how-many-orders/MAP.md) · [#206](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/206.md) | [4,001 requests](cards/B37/CRAB-APPLES.md) | [Log](results/original37.txt) |
| [B38](../missing-factors/MAP.md) · [#207](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/207.md) | [4,787 requests](cards/B38/CRAB-APPLES.md) | [Log](results/original38.txt) |
| [B39](../log-without-order-r2/MAP.md) · [#208](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/208.md) | [5,159 requests](cards/B39/CRAB-APPLES.md) | [Log](results/original39.txt) |
| [B40](../every-pair/MAP.md) · [#209](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/209.md) | [4,777 requests](cards/B40/CRAB-APPLES.md) | [Log](results/original40.txt) |
| [B41](../one-of-these/MAP.md) · [#210](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/210.md) | [1,741 requests](cards/B41/CRAB-APPLES.md) | [Log](results/original41.txt) |
| [B42](../too-many-rules/MAP.md) · [#211](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/211.md) | [45,444 requests](cards/B42/CRAB-APPLES.md) | [Log](results/original42.txt) |
| [B43](../same-score/MAP.md) · [#212](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/212.md) | [16,854 requests](cards/B43/CRAB-APPLES.md) | [Log](results/original43.txt) |
| [B44](../one-line-twice/MAP.md) · [#213](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/213.md) | [3,529 requests](cards/B44/CRAB-APPLES.md) | [Log](results/original44.txt) |

B36 imports B35. B37, B38 and B39 extend that chain in order. B40 also starts from B36. B41 follows B40. B42 uses B41 and B43 uses B41 and B37. B44 imports both B42 and B43. The small-grid comparisons in B36–B41 use three quotes, 0–2 lines, every comparison cap through that width and every assignment of disagreement flags. Separate sample runs use caps one and two on each study’s original example. Each of the nine additional readers includes five malformed requests.

## Unresolved

The 43-read optimum relies on a position-only mark. The unasked portions of our 92-call schedule can conceal variation across operating states. How much more should it cost to test a specified second state?
