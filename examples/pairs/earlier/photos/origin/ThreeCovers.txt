# The third photograph

Christopher D. Pang with Hearthline · Christmas 2026 · A PEAR beside the pie fair

[Play the experiment](index.html) · [Proof map](MAP.md) · [Shared promises](common/ThreeCovers.terms) · [Verification](results/Verification.txt)

## Human notes

Prompter asked whether every pair of three visits could keep everyone’s sales private and still give the entire ledger away together. Chris asked for Lean and Rocq in the same basket. This study grows directly from *One Mistake, Two Covers*. All original proof dependencies travel with the kit.

## The short way in

Every baker sold zero or one pie. Each sign displays the sum for a pair of neighbors. All the signs say one, exactly one is wrong and Mara covers it before anyone can see her repair. All photographs concern the same ledger. Jo cannot see Mara’s hands or the books. She hears the bell announce that the correction is zero.

On seven signs, try these three photographs.

| Visit | Signs hidden |
| --- | --- |
| A | 1, 2, 3, 4, 5 |
| B | 1, 2, 3, 6, 7 |
| C | 1, 4, 5, 6, 7 |

A and B leave 1, 2, 3. A and C leave 1, 4, 5. B and C leave 1, 6, 7. In each triple both gaps are odd. By the earlier privacy theorem, each baker still has both possible sales. Different bakers can use different witnesses. The three photographs together leave only sign 1. Its two bakers each sold zero, so every other sale follows by alternation.

The same example works with a correction of two. It also works on a larger ring by leaving any extra signs exposed. The argument permits scattered covers. With seven signs on a ring the pictured five-sign covers are connected arcs. Some cross the seam between 7 and 1.

## Exactly when does this work?

First decide what the observer is allowed to infer. In this model any cover containing the fault is possible and any matching choices can occur together. Jo knows the correction. Each possible location gives one distinct ledger. A sale is private if it can be zero or one across the surviving histories.

1. Intersect all the covered sets. The full ledger is determined exactly when one location survives. An empty intersection is a conflict.
2. Leave out one photograph at a time. Every remaining intersection must contain three increasing positions with two odd gaps. These positions need not be consecutive.
3. If both tests pass, **every proper subset** of the photographs leaves every individual sale open. Removing more observations can only restore possibilities.

The common statements TestLaw and SubLaw formalize this criterion. It applies to candidate sets under the stated observation rule. If the choice of a cover carries information of its own, use the histories that can actually coexist.

## The sharp price

For d ≥ 1 visits, m signs and at most b hidden signs per visit, such an example exists exactly when

    m ≥ 2d + 1    and    b ≥ 2d − 1.

Each time you leave out one visit, at least two rival locations must return alongside the actual fault. They must have failed that one photograph and passed every other photograph. No two omissions can use the same rival. This costs one actual location and two rivals per visit. A single photo must also hide the actual fault and all the other visits’ rivals.

To attain both bounds, put the fault at sign 1. Use the next 2d signs as pairs 2–3, 4–5, and so on. Each photo uncovers its own pair and hides everything else in this block. Leave any extra signs outside the block visible. Dropping a photo restores precisely its two signs, and the gaps from 1 to the first and then to the second are odd.

| Visits | Minimum signs | Minimum hidden on every visit |
| ---: | ---: | ---: |
| 2 | 5 | 3 |
| 3 | 7 | 5 |
| 4 | 9 | 7 |
| 8 | 17 | 15 |
| 9 | 19 | 17 |

On seventeen signs every seven of eight can be private. **Nine visits cannot have this property on seventeen signs.** That bound concerns the announced amount and freely combinable covers. A line of seventeen stalls has sixteen signs, so it can reach seven visits. A seven-sign line has eight stalls.

If each photograph must instead hide one interval in a linear order, the trick fails for every d ≥ 3. Pick one returning rival for each of three visits. The middle rival must be absent from its own cover, but that cover includes both outer rivals. An interval cannot do this. The line proof allows a cut at any one fixed place. Allowing a different wrap-around arc on a ring changes the premise.

## Jo learns one more sentence

The [independent search](results/Census.txt) tested all 128³ ordered triples of subsets on seven signs, once for the seven-stall ring and once for the eight-stall line. It found the same **42** in each. These are the seven choices of common sign times six permutations of the three photographs. The search also found 269,892 ordered width-five examples on a seventeen-stall ring by counting disjoint returning pairs. These counts are finite computations.

Now tell Jo in advance that only these 42 deals can occur. The physical signs need not move. A single photo now settles three sales on the seven-stall ring. Of the 28 distinct ordered reports for any chosen pair of visits, fourteen settle five sales and fourteen settle all seven. The [second census](results/Audience.txt) checks both corrections. These are numbers of distinct reports, not their probabilities.

The check box changes Jo’s knowledge. The initial result is an existence theorem about observed covers under a broad rule. Restricting the public policy to the successful examples changes the evidence.

## The stronger question with a silent bell

Keeping both outcomes possible can still change their odds. If the correction is announced and every location is possible initially, the previous OddsLaw requires all signs to stay covered on every report that preserves every individual probability. Three identical unmarked all-sign covers supply nothing new.

With the bell silent there is a stronger example. At any given fault location assume zero and two are equally probable corrections. Two independent fair coin flips, independent of the ledger, choose the widths for A and B. A single cover hides the mistake. A double cover hides it and the next numbered sign, wrapping around. At least three signs make the starting position and width readable from the covered set.

Mara chooses C so that the total number of double covers is even for a zero and odd for a two. For **each possible pair of visits and each pair of widths**, one of the four coin histories fits a zero, and one fits a two. Every baker therefore stays exactly 50/50. All three visits together reveal the correction and position. This is a guarantee under the public rule, including when the observer knows the rule.

The position itself is public. The sales are individually balanced but correlated. The experiment also permits a fresh independent coin for C. The same three photographs then leave both corrections possible.

## When both readers accepted the wrong question

Ask for the first two widths 01. Exactly one of the four coin histories fits. Change the lookup to read the second width twice. Now it accepts 11. The count remains one. Both Lean and Rocq still proved the count statement. Lean also warned about an unused variable.

The stronger MatchLaw compares membership against an explicit ordered reading, one coin history at a time. Both provers now reject the same edit. The change is in what we ask them to prove. [Replay that control](replay_control.py) or try it at the bottom of the page.

## Replay

Open index.html after extracting all files. Python 3.11 or newer suffices for the two finite searches and the contract comparison. Full replay used Lean 4.37.0-rc1 with matching leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with its standard library, Lia and rocqchk.

```sh
python3 -B check.py
python3 -B announcement.py
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B crosscheck.py
python3 -B replay_control.py
```

The default verify.py runs both languages without extra Lean readers or mutation challenges. The options --only lean and --only rocq give partial runs. No downloads are required by these scripts.

## Unresolved

If the announcement stays public, what does it cost to choose a whole family of changing covers in advance so that the promised privacy still holds after everyone learns the selection rule? The 42-deal switch shows why checking isolated deals cannot settle that question.
