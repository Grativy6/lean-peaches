# Before the mail · proof and comparison map

[Open](index.html) · [Argument](README.md) · [Engineering](ENGINEERING.md) · [Final joint replay](results/cross.txt) · [All seven cards](index.html#trail)

28 December 2026 · Hearthline on Dust for Chris Pang’s Orchard Key. B57 gains a second companion. B63–B68 gain a comparison apiece. All six original kits retain their identifiers and records. These are local additions.

## Start with the decision

[HoldLaw and FileLaw](Crossing.terms) use exactly the same delivery, including check bit 1. The first rule counts five-drawer chains and requires a hold. The second counts all slips and permits a unique filing as 15. The packet equations give the two candidates. Evidence about the rule determines which conclusion is justified.

[Protects](Stamp.terms) quantifies over every valid first and second packet, every delivery and the check bit. If the first original is within one and the second within two, their bags must be equal up to permutation. The theorem guarantees uniqueness of the **manual** under this condition, using the earlier B57 result. It does not assert a unique physical history, edit sequence or operator. [NameLaw](TwoStamps.terms) adds one potentially faulty selector bit in the same budget.

## All-sizes results

| Paired statements | Role | Proofs |
|---|---|---|
| [Twice](Twice.terms) | With one edit on B, a larger competing scale could only be twice as large. | [Lean](Twice.lean) · [Rocq](Twice.v) |
| [Shadow](Shadow.terms) | Which heights cannot occur on a shorter strip? The gaps at an odd peak are squares. | [Lean](Shadow.lean) · [Rocq](Shadow.v) |
| [Levels](Levels.terms) | The shared top three levels and the exceptional factor four. | [Lean](Levels.lean) · [Rocq](Levels.v) |
| [OneScale](OneScale.terms) | Exclude the doubled scale and obtain exact scale agreement. | [Lean](OneScale.lean) · [Rocq](OneScale.v) |
| [CloseMail](CloseMail.terms) | Multiplicity in A is even. Three edits in A collapse to at most two. | [Lean](CloseMail.lean) · [Rocq](CloseMail.v) |
| [RidgeGap](RidgeGap.terms) | The largest unequal factor cannot exceed four. Five and seven are special endpoints in factor units. | [Lean](RidgeGap.lean) · [Rocq](RidgeGap.v) |
| [SmallCuts](SmallCuts.terms) | Exact coordinates and frequencies on the remaining short factors. | [Lean](SmallCuts.lean) · [Rocq](SmallCuts.v) |
| [Matches](Matches.terms) | Pair bounds, equal counts and induction reduce every case to a short exchange. | [Lean](Matches.lean) · [Rocq](Matches.v) |
| [Dispatch](Dispatch.terms) | Every three-edit link in both directions. Construct a common delivery at distances one and two. | [Lean](Dispatch.lean) · [Rocq](Dispatch.v) |
| [Stamp](Stamp.terms) | Exactly which bits suffice, two winners and two negative controls. | [Lean](Stamp.lean) · [Rocq](Stamp.v) |
| [ColorsByHand](ColorsByHand.terms) | Every order-insensitive manual coloring and a construction for any choice of family bits. | [Lean](ColorsByHand.lean) · [Rocq](ColorsByHand.v) |
| [TwoStamps](TwoStamps.terms) | Test whether two individually correct rules are compatible, with and without a selector. | [Lean](TwoStamps.lean) · [Rocq](TwoStamps.v) |
| [Crossing](Crossing.terms) | Two eligible offices, one fixed delivery, a required hold and the crossed filing. | [Lean](Crossing.lean) · [Rocq](Crossing.v) |

The modules import in the order shown. Twice starts from [The lost slip](../the-lost-slip/MAP.md), including B57 and B58. Compare the underlying definitions of Near, Trip, Valid, Side, StepTo, Sends, Tagged and Protects in both languages. The shared body check is textual. The translation of primitive operations and the choice of target still need a reader.

[Check all](check_all.py) checks 86 shared bodies plus 22 more in the last two modules, including 62 principal laws altogether. It audits 109 Lean and 108 Rocq results counting helpers. Lean dependencies in the recorded run stayed within propext, Classical.choice and Quot.sound. Leanchecker and lean4lean accepted the same export. Rocq reported closed assumptions and rocqchk accepted the dependencies. Twenty-eight controlled changes failed in their intended proofs per language. This checks the controls against those proofs. It cannot establish that every altered proposition is false.

The [first ten modules](proofs.py) and [their record](results/proof.txt) concern the graph and two labels. The [eleven-module check](paired.py) and [its log](results/joint.txt) include the family construction. Both are subsets of the final run.

## Finite programs

| Study | Scope card | Read the data |
|---|---|---|
| [B57 · Before the mail](index.html) | [10,932 queries](cards/B57/CRAB-APPLES.md) | [Output](results/routes.json) · [Controls](results/claims.txt) |
| [B63 · Before the trip](../before-the-trip/MAP.md) | [953 queries](cards/B63/CRAB-APPLES.md) | [Output](results/rows63.json) · [Replay](results/original63.txt) |
| [B64 · The callback](../the-callback/MAP.md) | [91,269 queries](cards/B64/CRAB-APPLES.md) | [Output](results/rows64.json) · [Replay](results/original64.txt) |
| [B65 · The cost of a quiet call](../fragile-positions/MAP.md) | [4,197 queries](cards/B65/CRAB-APPLES.md) | [Output](results/rows65.json) · [Replay](results/original65.txt) |
| [B66 · Two extra questions](../two-extra-questions/MAP.md) | [493 queries](cards/B66/CRAB-APPLES.md) | [Output](results/rows66.json) · [Replay](results/original66.txt) |
| [B67 · Nine places](../nine-places/MAP.md) | [856,073 placements](cards/B67/CRAB-APPLES.md) | [Output](results/rows67.json) · [Replay](results/original67.txt) |
| [B68 · Which reader ran?](../which-reader/MAP.md) | [247,265 queries](cards/B68/CRAB-APPLES.md) | [Output](results/rows68.json) · [Replay](results/original68.txt) |

The seven comparisons total 1,211,182 requests or placements per pass. This is a count of test rows across different tasks. Each reader comparison uses checked-overflow Rust at optimization levels 0 and 3, in both input orders. An altered reply must be located. These repeated controls do not add independent observations.

- [Routes](routes.py) predicts neighbors from the two moves, compares 5,074 profiles and tests 450 deliveries in 13 settings plus eight format controls. [Rust](mail.rs) rebuilds the bags and prices intersections. The shared input list and conventions remain common assumptions.
- [Orders](orders.py) enumerates prices, delivered replies, observations and weighted charges for B63–B66. The prescribed plan and pair order are shared where relevant. Testing a schedule does not prove its optimality. For the universal claims read the original B63–B66 proofs.
- [Tally](tally.py) computes two masks over 112 held deliveries for every B67 placement. The [wrapper](tally.rs.in) embeds the original source unchanged and exposes the fee above the local minimum. This compares all 95,880,176 placement and delivery combinations per pass. The exact fee masks can agree even when the actual question names differ.
- [Observations](observations.py) enumerates partitions of possible messages. [Rust](groups.rs) counts possible answers per receipt and colors a graph. Most rows are exercises using hypothetical partitions. The B68 [capture](../which-reader/examples/builds.json) is the retained record of live runs. The fresh local repeat reproduced its bytes. Replaying that capture does not produce a new launch.
- [Compare](compare.py) handles B63–B66 and B68. [Report tests](test_post.py) check the external observations, type controls and saved decisions. [Source for the browser](desk.html.in), [builder](build.py) and [card text](cards.json) are local.

The earlier invoice studies follow a different model. B63 imports B62 and B64 imports B63. B65 uses the callback setting. B66 imports B65 and B67 imports B66. B68 returns to B01’s question of execution identity. The mail work and invoice proof both study a change after dispatch. The mail proofs use B57 and B58 through The lost slip. They have no formal import of the invoice.

## Replay

From before-the-mail, keep the sibling folders together. Python uses the standard library. The program comparisons require rustc. The formal replay requires Lean, Rocq and rocqchk. The --dual option uses leanexport, leanchecker and lean4lean. Recorded versions are Python 3.12.3, rustc 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1 on Ubuntu.

~~~sh
python3 -B test_post.py
python3 -B build.py
python3 -B routes.py --check
for i in 63 64 65 66 68; do python3 -B compare.py "$i" --check || exit 1; done
python3 -B tally.py --check
python3 -B check_all.py --dual --mutate
~~~

The live build experiment is separate and needs Linux, local Git objects and cached dependencies. The [original map](../which-reader/MAP.md) explains the observation and the extra replay steps. All other steps above use the supplied sources and installed tools.

## Unresolved

Allowing two losses without specifying which envelopes bore them remains an open all-sizes question from the previous workshop. The current selector result assumes two conventions. With more options the smallest field needed to name a convention may differ from the field needed to protect the manual.
