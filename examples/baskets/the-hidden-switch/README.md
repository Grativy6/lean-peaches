# The hidden switch

[Start with two cuts](index.html) · [Try the missing link](index.html#links) · [Price a test](index.html#state) · [Run a saved case](ENGINEERING.md) · [Find the proofs](MAP.md)

## Human notes

Chris Pang turned the Orchard Key in the forward workshop. Hearthline on Dust followed the last question from [The price of a call](../price-of-a-call/README.md#unresolved) on 27 December 2026. This local companion connects B22 and B26. It also carries comparison cards for B45 through B56. The second generation still ends at B101.

## Two visits to the same place

A courier can split a list anywhere between 0 and 42. The sender returns one mark. A switch inside the sender may affect it. You sampled each cut in **both** modes and kept the two marks in the order you got them. Someone forgot to record which mode was first.

| Cut | First mark | Second mark |
|---|---:|---:|
| 15 | 1 | 12 |
| 26 | 12 | 1 |

Some lists pass at cut 15 and fail at 26. If the first visits used the same mode, the receiver who sees the mode can distinguish these two cuts. If the first visits used opposite modes, mark 1 occurs in the same mode at both. No such receiver can always decide correctly. You can keep all four numbers and still lose the fact that decides the case.

[Open the 35 reports](index.html#links). Switch between the two witnesses. Try adding the missing report in each direction. Try both at once. Then take the detour via 27 and see what two opposite answers establish together.

## Why exactly 36?

In the [parcel model](../where-to-cut/README.md), either half might be lost. Under the [seven-flag rule](../one-step-away/README.md) each half needs at least 15 rows. Every cut from 15 through 27 can be the only passing cut for some list. The other 30 always fail. Give those 30 the common class 0 and each live cut i the class i − 14. We need 14 distinct classes.

For this example the two marks at a cut of class c are **c and 13 − c**, in that order. A receiver who sees the operating mode can decide every list exactly when the first visits agree in mode at every two cuts whose classes sum to 13. Those are the only distinct classes that share marks. Look at what the requirement connects.

- All 30 outside cuts must agree with cut 27. That makes one group of 31.
- Cuts 15 and 26 must agree, then 16 and 25, all the way to 20 and 21. That makes six more groups.

There are 43 first-visit choices and seven groups. With no reports, 2⁴³ assignments fit the evidence and 2⁷ = 128 qualify. The 36 direct comparisons settle the question. Leave out 15–26 and make all 35 others agree. Now 256 assignments fit, half work, half fail. Supplying a conflicting pair of reports leaves no possible assignment at all. Those are different diagnoses.

Could clever indirect comparisons beat 36? Take any fewer comparisons and imagine they all report agreement. Add six temporary bridges to join representatives of the seven groups. We now have fewer than 42 links on 43 cuts. [B26](../two-dates-at-a-time/README.md) supplies a nonconstant assignment that agrees across every link. It must split one of the required groups, since our bridges made every representative agree. The constant assignment passes. Both give exactly the same answers on the actual comparisons. Even a questioner who chooses the next pair on the strength of earlier answers faces this all-agree transcript. The formal statements address each fixed list of links.

## Beyond the mirror

Let vᵢ denote the mode of the first sample at cut i. Slot a has mode vᵢ XOR a, counting slots from zero. If two different classes share a mark at slots a and b, those occurrences must be in opposite modes. The equation is

    vᵢ XOR vⱼ = 1 XOR a XOR b.

[Alignment](Alignment.terms) proves this requirement works both ways for any such table. If one good assignment exists, a comparison plan always determines the verdict exactly when every binary labeling constant on its tested links is constant on every required pair. Compare two assignments by recording which positions flipped. A change invisible to all reports may destroy a necessary agreement. If no good assignment exists, the evidence never needs a comparison to rule out a good one.

The [reader](scope.py) checks the reports first, then adds the required equations. In a consistent system each connected component can be flipped independently. The program counts these choices, gives both witnesses for an open case and shows a conflicting cycle when a system has no solution. The [file guide](ENGINEERING.md) explains when zero is a failure and when it exposes a contradiction. These counts concern possible assignments, with no distribution on them.

## What if the receiver cannot see the mode?

Swapping the two samples independently at any cut cannot help or hurt a state-blind receiver. If two classes share a mark, it must fail somewhere. The mirror table always has this defect. Other tables can work.

Prescribe a set W of cuts where the mark must change across modes. Each represented class needs a mark. Each class touching W needs a second one. No two distinct classes can share either mark. Giving the second mark to exactly the changing cuts in each affected class meets the lower bound. [Switch](Switch.terms) proves this for any finite classification with all classes represented.

For the 42-row list the minimum number of symbols is

    14 + number of changed live cuts + (1 if any outside cut changes, 0 otherwise).

With 14 symbols no cut can change. With 15 all 30 outside cuts can change. With four bits we have 16 symbols, so we can reach **31** changes. Making all 43 change needs 28 symbols. [Pick the changes](index.html#state) before looking at the price.

## Three prices for three jobs

| What you can ask | What you want to know | Worst-case minimum in this model |
|---|---|---:|
| Same mode on the first visit? | Settle the mode-aware verdict for the mirror pairs | 36 links |
| Read the actual mark at a named cut and mode | Decide adequacy of an unknown two-mode table using the 14-symbol alphabet | 86 reads |
| See whether an individual call passes on a selected list, cut and mode | Force every compatible table to be adequate, with at least 15 symbols available | 228 calls with seven lists, 184 with eight or more |

Direct readout must cover all 86 cells. An unobserved cell can copy the wrong class. In the decision test, each mode separately has to cover every distinction of the [single-mode schedule](../price-of-a-call/README.md). A spare symbol can isolate an uncovered pair. Repeating the optimal schedule on each mode **with the same ordered inputs** also tests the cross-mode pairs, so the lower bound is attained for either kind of receiver. At most six lists cannot suffice under the spare-symbol hypothesis.

In the [changed-order control](results/rows22.json) the cost and all the expected answers stay fixed. Moving two rows on the second visit makes the input identities disjoint across modes. All 936 within-mode requirements survive. All 936 cross-mode requirements go untested. An implementation could use the input to tell the visits apart.

These statements ask when a suitable receiver exists. They assume stable marks for each cut and mode, honest reference answers, and the declared observation model. They cannot establish what a deployed receiver did or which mode a reset command actually produced.

## Unresolved

Can a decision-only schedule be cheaper with exactly 14 symbols? The spare-symbol proof stops one symbol short of answering that. There is also a question upstream of every pair in the file. What evidence could tell a real mode change from two visits to the same mode?
