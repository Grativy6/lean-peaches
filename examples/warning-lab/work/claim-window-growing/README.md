# Move one bit

[Open the interactive reader](index.html) · [Proof in words](ARGUMENT.md) · [Lean and replay map](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline. This follows the earlier 4,200-bit false alarm. The contract stays fixed. Among n labeled runs, spell out every subset of up to k changes and give all larger subsets a single shared warning.

When n > k, the warning costs one more bit exactly when the number S of legal subsets is a power of two. We want to know which observations can tell a genuine power from a larger count of the same binary length.

## Same row, opposite answers

The reader starts at 24 swaps and a target of 2^4200. Its leading one and its length of 4,201 binary digits are given. Also read the remainders modulo 131,071, 524,287, 8,191 and 29. Spend 125 more digits however you like between the two ends. Count the high digits immediately **after** the leading one.

| High | Low | Could a different legal count match all those readings? |
| ---: | ---: | --- |
| 34 | 91 | Yes |
| 33 | 92 | **No** |
| 32 | 93 | **Yes** |
| 31 | 94 | No |
| 30 | 95 | No |
| 29 | 96 | Yes |

The closest row for both bold cases is

    469474466892517312802037171625325127368965683314425877

Its count has 93 trailing zeros and its first extra one appears at digit 34 from the left. When you move one digit to the right, you stop reading that one. The new low bit already agrees.

## What is the last budget that always works?

Here “works” means a false match exists for **every** split. The row may depend on the split. All three limits below are exact.

| Target | Remainder tests | Last budget | Low digits that rule out every imitation one digit later |
| --- | --- | ---: | --- |
| 2^4199 | First three | 130 | 3, 4, 10, 11, 34, 48, 109, 114, 129 |
| 2^4200 | First three | 128 | 0, 11, 15, 79, 82 |
| 2^4200 | All four | 124 | 92, 94, 95 |

There are 132 + 130 + 126 = 388 splits in the three larger budgets. [Lean checked each one](SplitTotals.lean). There are 371 with a witness and **17 without one**.

At exponent 4,199 the fourth test rules out any matching row before we spend a single digit. For 24 swaps a real hit can never have an exponent congruent to 25, 26 or 27 modulo 28. This applies to all run counts. The earlier false alarm’s exponent is 4,199, which leaves 27. At 4,200 the remainder is zero.

## The general rate

Fix a positive allowance k, fixed positive remainder moduli and an exponent progression consisting of the multiples of a positive integer t. Give the observer the binary length, the leading one and the remainders. Let b be the target exponent.

If the requested remainders are attainable throughout that progression, the sharp guaranteed rate for false matches on every split is **one extra visible digit per k exponent steps**. A fixed setup cost is allowed. More precisely, for a rational rate a/h, there exist fixed C and B so that for every multiple b ≥ B of t every split up to max(0, ⌊ab/h⌋ − C) admits an imitation exactly when ak ≤ h. If some target remainder on the progression is impossible, the guarantee fails even for zero extra digits. A finite test decides that condition.

This is a worst-case guarantee over all sufficiently large exponents in the progression and every split. Particular lengths and splits can do better. The exact theorem at one swap even removes the setup estimate.

For the three original tests at k = 24 every exponent is attainable. Adding 29 changes the rule. The guarantee then holds exactly at rates a/h ≤ 1/24 and steps t divisible by 4 or by 7. [Checked examples](NextExponent.lean) · [General classification](CompleteRate.lean) · [Any fixed positive combined modulus](AnyModulus.lean).

## Unresolved

A false match compares an ordinary legal count with a proposed power. It does not require another row to realize that power. The [one-step theorem](OneStepAway.lean) starts from a genuine hit under a stated size condition and produces a later false match with the same readings. At one swap both rows are exhibited.

Neither a possible imitation nor the absence of an imitation establishes a new hit. The full classification of genuine hits for all allowances remains open.
