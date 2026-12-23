# One bit, four ways

[Open the reader](index.html) · [Argument](ARGUMENT.md) · [Lean map and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. This experiment starts at an unknown row **where overflow is already possible**. The original warning still has exactly one shared label. The private bit is part of a separate prediction question.

## One promise

At row n, the legal count is the number of subsets of up to k changes among n labeled runs. One extra label stands for all larger subsets. A bell marks a run count at which adding that warning increases the minimum fixed message width.

You know k and you know n is at least k + 1. You may read whether the legal count is odd or even at specified offsets from n. You get a single private bit from someone who knows n. **When will the bell ring from here on, including right now?**

Each public query reads one parity at an offset of your choice in a recording. We count queries in the worst case. Elapsed time, producing the recording and processing the answers are outside this cost.

## Fourteen swaps

Only row 29 rings. Every number in this table is a minimum in Lean, including the control. The starting row can be arbitrarily large.

| Access to parity readings | Private bit | Minimum readings |
| --- | --- | ---: |
| From offset zero, no skips | After reading | 14 |
| Choose positions in advance | After reading | 10 |
| Each question may use earlier answers | After reading | 8 |
| Each question may also use the private bit | Before reading | 5 |
| Same early access, bit required to mean “at or before 29” | Before reading | 8 |

[AllFour](AllFour.lean) connects the five answers to the earlier all-row proof for fourteen. No assumption about the uniqueness of the hit remains in these results.

## Try it

- In [the reader](index.html), choose **Reset**. At row 17 the first bit points to phases 0 through 7. **Finish** finds the bell twelve steps ahead. Select **Same phase** to move to 33. All parity readings still agree with 17, but the note selects a different tree and the answer is silence.
- Select **Early flag**. Knowing in advance whether the bell has passed still leaves all fifteen live rows in one group. The best worst case goes back to eight.
- Choose **Edit ten positions**. Remove offset 0. The display finds two live starts with identical readings and a third, late start with the same readings. Three different futures cannot share just two labels.
- A separate exhaustive check found **106** working ten-position subsets of the sixteen offsets. Each works with the ordinary private flag. The formal lower bound also allows repeated positions and offsets beyond one period.

## Back to every allowance

For any positive k and any w, with the first w consecutive parity readings and one private bit, **exact prediction is possible if and only if w ≥ k and the only hit is 2k + 1**. [Consecutive](Consecutive.lean) proves both directions. With the entire parity recording available the same uniqueness test still applies. Without any public recording, a private message just large enough for k + 2 states works exactly under the same uniqueness condition, even after rounding its width up to bits.

[PublicPhase](PublicPhase.lean) gives a more general equivalence between a finite private budget and the absence of later hits. It needs no prior proof that the list of hits ends.

## Unresolved

At sixteen swaps, the first sixteen parities plus one private bit suffice exactly if 33 is the only hit. That unbounded question stays open. The exact prices 10, 8 and 5 concern fourteen. They have not been extended here to arbitrary allowances.
