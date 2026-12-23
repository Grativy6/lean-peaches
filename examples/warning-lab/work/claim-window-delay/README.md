# Three clocks

[Open the offline reader](index.html) · [Proof in words](ARGUMENT.md) · [Replay and sources](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. The main room studies actual hits. Room A brought the normalized degree, its splitting rule and the construction that forces a loss. This chapter joins those results to the search for hits.

## Pin two rows. Give them to somebody else.

Allow at most 17 swaps among n labeled runs. The sender reports the precise subset that changed. All larger subsets share one overflow warning. A **hit** means that adding the warning increases the minimum fixed width. It happens exactly when n > 17 and the legal count is a power of two.

Open **Three clocks**. Pin 38 and 47, then choose **Try another trio**. The replacement clocks pass both tests. On the complete list they miss 142 and 143. Pin 142 and choose **Original**.

**Those three rows identify the only working trio, up to order.** The moduli are 19, 37 and 67. Any two of the 21 rows allow a different trio. Lean proves both minimums under the comparison rule in [Clocks](Clocks.lean). Each clock compares a proposed count with an earlier row where all subsets fit. A disagreement rules out the candidate. Agreement leaves it unresolved.

The separate survey found **28 identifying triples among 1,330**. Lean proves that at least one of 142 and 143 must be kept and that both produce exactly the same pairwise disagreements. The count of 28 is a finite calculation.

## How much does this prove about 17?

Both arguments below establish that **35 is the only hit**, with no upper limit on the run count. The answer was known. The new question is what information can force it.

| Route | First restriction | Remaining work |
| --- | --- | --- |
| [Branch degrees](End17.lean) | The degree tree leaves 474 later rows. The divisor test reduces them to 21. | Three clocks reject all 21. No final power flag is needed. |
| [Factor pairs](Seventeen.lean) | The divisor test alone leaves 451 later rows. | Eighteen clocks reject all 451 without building the tree or summing any candidate row. |

The first route computes polynomial coefficients, including scaled counts as constant terms. Zero final flags says something precise about the interface. The second route is the stronger example of avoiding candidate counts. Both share the same divisor theorem and comparison rule.

## Two ways to test the limits

**The branches.** At three swaps, row 7 and row 15 both give depth six. Row 23 breaks the tie at depth eleven. On this level the first changes cost two steps on one branch and one on the other. The sum is at most the allowance at every level. At 46 swaps the degree-two branch at 10 modulo 128 has completely constant depth. Both places vanish when it splits. They cannot return in a later layer.

**Blind spot.** With 17 swaps, row 35 wins and 36 loses. The complete table of disagreements looks the same. Swap the two inputs, then turn on **Keep one bit**. For this pair the last bit of the row number restores the answer. Lean proves the same obstruction and repair for every odd allowance from three upward.

## Unresolved

For every odd k ≥ 3 the proved search asks at most k(2k − 2 − ⌊log₂ k⌋) final yes/no questions after coefficient and divisor work. The rule still leaves open whether every odd allowance from five up has only its halfway hit. At even allowances the general effective last-row problem remains open. The known loss in available places bounds what could happen, while the answer for an isolated candidate needs a separate argument.
