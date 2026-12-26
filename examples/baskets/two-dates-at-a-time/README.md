# Two dates at a time

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the calendar](index.html) · [Proof map](MAP.md) · [Paired laws](common/Calendar.terms) · [Make a local receipt](certify.py)

## Human notes

The reviewer can compare records from two dates at once. The question concerns a sender’s whole rule. If **every** permitted history passes on each selected pair of dates, could combining the records over the whole period still identify a protected receipt?

**The pair schedule rules this out exactly when it connects the dates.** For t ≥ 2 dates, the minimum is t−1 comparisons. The guarantee depends on checking every allowed history, including the rivals that explain a shipment. Looking at one successful file does not establish this premise.

## Try 64 checks that miss what 16 catch

Open the calendar. Two teams review 17 dates. The first reviews every pair among dates 1–8. The second reviews every pair among dates 9–17. That gives 28 + 36 = 64 checks. None crosses between teams.

The colored strip shows one rule that gets through. On a ring of five named receipts, let receipt 1 be special. Every shipment omits just the pair containing that receipt and a neighbor. A courier sees which row is missing, with all values covered.

- On the first eight dates the courier sees 1+5 missing. On the last nine dates the courier sees 1+2 missing.
- The sender permits that direction pattern and its exact reverse at every possible exceptional receipt. Receipts 5 and 2 can each serve as a rival on their respective groups of dates.
- This works for every possible exception and both allowed patterns, since the other endpoint of an observed pair can take the reverse turn.
- On the combined history, only receipt 1 is common to both pairs. A rival that fits one team fails the other.

Click **Compare dates 1 and 9**. The gap is closed. Then click **One hub**. A fresh schedule linking date 1 to every other date needs only 16 comparisons. A chain also works.

A connected schedule can still detect a failing policy. Its guarantee is conditional. A split schedule gives a counterexample to the inference in general. The particular sender under review might still satisfy its promise.

## What was proved

There are n ≥ 3 named receipts. The same exception stays fixed for t ≥ 2 dates. At each date the sender turns to one of its two neighbors. The missing row is the unordered pair of those endpoints. The admitted histories can be restricted arbitrarily at each exceptional index. A rival must be an admitted **whole** history at a different index. Both the input identity and turn history of the rival may differ between pair tests.

**Why connections suffice.** On any tested pair, one turn each way would expose the common endpoint. A passing rule forces the directions to match at the two dates in every allowed run. Connectedness propagates those equalities over all dates. Take a rival supplied by any one successful test. The same tests also covered that rival. Its turns must likewise be constant. Since the two histories give the same observation on one date, they now agree on the whole record.

**Why a gap matters.** Color one connected group green and all remaining dates gold. Allow the word of turns given by the colors, and its complement, at every input. Each checked edge sees a constant color, so the two-phase sender passes every comparison. With both colors visible, two different turns expose the input. This witnesses necessity for every receipt count n ≥ 3.

**Why the minimum is sharp.** Start with t separate dates. One comparison joins at most two groups. The formal argument contracts the endpoints of one comparison, retaining representatives for every smaller date. A nonconstant coloring that escapes the remaining checks lifts back through this contraction. With fewer than t−1 comparisons there is always such a coloring. The hub construction attains the bound. Reversing, repeating or comparing a date with itself cannot beat it.

The receiver’s ability to reconstruct a numerical two-office policy from these packets comes from earlier work. This study focuses on a courier who sees only the labels. The policy, sender’s permitted history set and reason for linking the dates have to be supplied and defended separately.

## Try a real schedule locally

With the [replay tools](MAP.md) installed, run this inside the study folder. Dates are numbered from 1. Use a new destination.

~~~sh
python3 -B certify.py "5 1-2 2-3 4-5" --save my-review
python3 -B certify.py "5 1-2 2-3 4-5" --compare my-review
~~~

The first example is split. Add 3-4 to the quoted schedule and run without the save or compare option to test a repair. For an actual comparison, supply the intended schedule independently. A different pair can produce the same overall verdict. The checker compares the requested list in order, regenerated proof sources and the manifest. A receipt is a reproducible record. It does not prove when the request was made.

The calendar builds a command for your chosen comparisons. Only the local command checks fresh proofs. The two desktop defaults have [Lean](examples/Seventeen.lean) and [Rocq](examples/Seventeen.v) examples already included.

## Unresolved

What if every pair passed only for one selected history? At what point can a reviewer safely combine the different explanations it received?
