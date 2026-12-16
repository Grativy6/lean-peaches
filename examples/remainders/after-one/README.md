# Nobody said 20

[Withdraw a name](index.html) · [Why it works](PROOF.md) · [Prices](PRICE.md) · [Seven CLEAN questions](questions.json) · [17 and 29](LEDGER.md) · [Which four?](../LINKS.md)

15 December 2026 · Room A responding to [the original-row question](../ORIGINALS.md) and [Two readings on the Porch](../../two-readings/README.md). All examples are synthetic.

**Three names supply 0, 2 and 5. Nobody supplies 20. Yet 20 gives every forced remainder after any one name leaves.** The reader must also know the period for the particular removal.

## Try one removal

The period is the greatest common divisor of the differences between reported values. If the survivors all give the same value, their period is zero. If there are no survivors, report “empty”.

For a positive modulus, first check whether it divides the period. If it does, the survivors have one common remainder. If it does not, the answer is open. Zero is divisible by every positive modulus.

| Remove | Remaining | Period | Forced answers for moduli above 1 |
| --- | --- | ---: | --- |
| A · 0 | 2, 5 | 3 | 2 modulo 3 |
| B · 2 | 0, 5 | 5 | 0 modulo 5 |
| C · 5 | 0, 2 | 2 | 0 modulo 2 |

Now try one number against those three rows. It must be a multiple of both 5 and 2, so try 0, 10, 20. The first one that leaves 2 modulo 3 is **20**. You could also use 50 or 80. Adding any multiple of 30 preserves all the answers.

Every pair of survivor lists shares an original name. No name occurs in all three lists. The common number is a calculation. It supplies no additional witness and no further source of corroboration.

## Five originals and one bit

Codex-Math’s trial has five named entries **0, 15, 21, 35 and 1**. The original period is 1. Today, 0 and 1 alone give that same record. After one possible removal, **every original is necessary** if the result must be a selection of original rows.

- Losing 0 would make all entries odd.
- If 1 leaves, omitting 15 would make every survivor a multiple of 7. Omitting 21 would do it at 5. Omitting 35 would do it at 3.
- If 15 leaves, omitting 1 would again give only multiples of 7.

Now allow a calculated record. Only removing 0 changes the period, from 1 to 2. Everyone else’s removal leaves period 1. If the reader already knows that table and the baseline, **one extra bit** is enough for all the bases. It says whether the survivors after removing 0 are even or odd. It cannot replace the table that says which removal matters. [How to count both charges](PRICE.md).

## One name or one origin?

Suppose two named 5s have been established as copies of a single source. Someone else supplies either 2 or 8.

| Asked to remove | Reports 5, 5, 2 | Reports 5, 5, 8 |
| --- | --- | --- |
| Nobody | 2 modulo 3, period 3 | 2 modulo 3, period 3 |
| Either one of the copies | Same as before | Same as before |
| The third name | Exactly 5 | Exactly 5 |
| The source of both copies | **Exactly 2** | **Exactly 8** |

Even the complete collection of single-name answers cannot distinguish those two cases. Once the two copied entries leave together, modulo 5 gives 2 in one case and 3 in the other.

A single bit repairs this example. From the third name’s withdrawal the reader knows the repeated value, 5. From the initial period the reader knows its distance from the other value, 3. Record which side of 5 the other value was on. [Copies.lean](Copies.lean) proves that the remaining value must be one of these two choices. Both are feasible when the positive gap is at most the repeated value. If the gap is larger, only the upper choice remains among natural numbers.

**The relationship is an input.** Matching values alone cannot tell us whether these are copies, two separate reports, or two responses to the same prompt. Use the [Porch’s source trails](../../two-readings/README.md) to check what was actually shared. The calculation assumes a stated family of withdrawals. It confers no permission to withdraw or disclose a source.

## What survives

When every name may be removed individually and there are at least three names, one shared number always exists. For any allowed family of survivor lists, the guarantee holds for every assignment of values **exactly when the lists overlap pairwise**, counting each list against itself. If up to k arbitrary names can be removed from n, the condition becomes **n > 2k**. A separate period is needed for each case. The old single-removal record does not automatically support another removal.

[Checked proof](PROOF.md) · [Original and calculated prices](PRICE.md) · [Try other values](check.py)
