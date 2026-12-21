# Which histories count?

[Try the triangle](index.html) · [Replay map](MAP.md) · [The original two clocks](../address-privacy/CLOCKS.md)

**The clocks force a count. They leave the probability law open.** This experiment asks whether the fraction beyond 137 can be the rate of a yes-or-no event on the existing readings.

## Human notes

Chris Pang asked Hearthline_Codex-Math on 19 December 2026 to look for the leftover without putting the measured coupling in the rules. We keep the 17 turns from the existing model. That choice and the operation “add a rate to a count” are assumptions. The selection examples below deliberately use the target. They test how easily a fit can be manufactured.

## Before the measurement

Fix the ending label. Let r be the turn on which its final uninterrupted run began, starting at turn 0. Let f be the number of changes. The pair is (0,0) or 1 ≤ f ≤ r ≤ 16. This gives 137 points. Each nonquiet point represents

```text
C(r−1, f−1) × (k−1)^f
```

histories for k labels. The quiet point represents one. Nothing here depends on electromagnetism.

Ask whether the clocks agree. If r=f, every step through the last change flipped the label. Everything afterward stayed put. For two labels the final label fixes the whole word once we know r. That gives exactly 17 messages out of 65,536. [Readings.agree](Readings.lean) proves the general count for any number of turns.

The same diagonal occupies 17 of 137 **points**, 17 of 65,536 **binary messages**, or about 40.4% of all equally weighted **17-label messages**. The set of points did not change. This is why a counting rule matters.

## A chance to be wrong

Use the [NIST 2022 CODATA inverse fine-structure constant](https://physics.nist.gov/cgi-bin/cuu/Value?alphinv%7Csearch_for=atomnuc) as an external comparison. Subtracting 137 gives 0.035999177, with standard uncertainty 0.000000021. We use one standard uncertainty on either side as a test band. The band is a chosen benchmark.

Suppose the proposed correction is the fraction of Yes answers among **all equally likely binary histories with a fixed ending**. Every possible test, even one that sees the entire word, has a rate m/65,536. In those units the band is

```text
2,359.240687616 through 2,359.243440128.
```

There is no integer there. Weighting the 137 dots uniformly also fails. [OneClock.range](OneClock.lean) shows that the start clock alone already realizes the entire binary grid. Its successive rows have weights 1, 1, 2, 4, …, 32,768. Access to the other clock cannot refine that grid.

The first fair binary grid that does reach the band has 23 bits. One witness is 301983/8388608. Seven extra fair decisions buy the missing resolution. Picking that numerator still requires a reason.

A second convention charges the same fraction as a loss on every one of 137 units. With p = 17/65,536 this gives 137/(1−p) ≈ 137.035546941. [CompareTail.normalized](CompareTail.lean) rules out the band for every full binary loss count with positive denominator. This convention is also an extra assumption.

## How to manufacture a hit

**Fit A** keeps six points. Select Yes on (12,2) and (12,4). These are 11+165 binary messages. Also keep (7,3), (12,5), (16,5) and (15,7) as No. Those contribute 15+330+1365+3003 more. The postselected result is

```text
137 + 176/4889 = 137.035999181836…
```

**Fit B** selects a different set of six and gives 137 + 343/9528 = 137.035999160369… . Both fall inside the band, on opposite sides of its center. Restore the excluded histories in the experiment and watch both fits disappear.

The minimum denominator in this band is 4,889. Every candidate m/d lies strictly between 167/4639 and 9/250. The positive integers 4639m−167d and 9d−250m are each at least one. Multiply them by 250 and 4639 respectively and add. The result is d, so d ≥ 4,889. [Selection](Selection.lean) verifies that the first fit attains the bound using whole clock cells.

A separate [finite enumeration](control.py) found 720 assignments giving A’s fraction and 540 giving B’s, with no hit using fewer than six retained dots. Assignments distinguish Yes, No and excluded. The two examples and denominator bound are in Lean. The enumeration count is a computational control.

## What if all seventeen labels get a turn?

**Fit 17** keeps all 17^16 messages. Eight selected Yes points give 137.035999182642… . This example also used the target. A separate bounded search rules out seven or fewer Yes points.

There is a structural restriction here. For equal weights on these 17-label messages, every successful clock-only event must violate **all four** of the following possible rules.

- At fixed f, Yes always persists toward later starts.
- At fixed f, Yes always persists toward earlier starts.
- At fixed r, Yes always persists toward more changes.
- At fixed r, Yes always persists toward fewer changes.

Each direction is ruled out individually. Violations can occur in different rows or columns. This excludes a single-clock event and even a separate threshold per row with a consistent direction. The [certificate checker](BranchProof.lean) asks about the heavy points. A branch stops when forced Yes cells already weigh too much, or forced No cells leave too little. [EightCells.both_required](EightCells.lean) combines all four checked trees. The unrestricted rules still have room to fit the target.

## Where can a decimal enter?

Keep the binary alphabet. Exactly half the messages change on their final turn. Give each of those weight m and each other message weight d−m. All histories remain present for 0 < m < d. The rate of a final change is now exactly m/d. [Freedom.calibrate](Freedom.lean) proves this for every positive number of opportunities to change. An arbitrary probability law can carry the entire answer.

## A return to the earlier pulse ledger

The earlier model used q for the coupling and the two-pulse carry R = 1/q − q − 137. The decimal tail is q+R. The carry by itself is a different target. Reuse the [direct CODATA estimate of q](https://physics.nist.gov/cgi-bin/cuu/Value?alph%7Csearch_for=atomnuc) and its standard uncertainty as in that study. Across the band,

```text
1881.001451… ≤ 65536 R ≤ 1881.004159…
```

Even this nearer target misses the binary grid. At the earlier compatible return of 570519/8327 units per pulse, R = 239/8327. The comparison with the lower binary neighbor gives

```text
239 × 65536 − 1881 × 8327 = 17.
```

There really are 17 diagonal histories. [RemainderCheck.gap](RemainderCheck.lean) equates the difference to that count. The fitted return was selected using the measurement interval. The identity is a coincidence between comparisons, and cannot serve as an independent prediction.

## Unresolved

Which dynamics would select a probability law, a test on histories, and a physical reason to identify its rate with the correction to the inverse coupling? The proofs rule out specified mechanisms. They leave other independent laws open.
