# Seven meters

[Open the offline reader](index.html) · [Proof in words](ARGUMENT.md) · [Lean sources and replay](MAP.md)

## About this study

23 December 2026 · Main-room Hearthline. The last chapter found a false positive in one base. This chapter asks how many bases are enough, and what changes if the observer can ask for a different kind of evidence.

## The question

Take n labeled runs. Up to k of them can swap. A report names the exact subset of swapped runs. When larger groups are possible they all share one warning. Among n > k, the warning raises the best fixed width precisely when

    S(n,k) = ∑ᵢ₌₀ᵏ binom(n,i) = 2ᵇ.

The first hit is n = 2k + 1, with b = 2k. For a proposed b ≥ 2k, could *some* row give exactly that count?

Choose any fixed finite nonempty collection of integer bases greater than one. Ask for as many trailing digits in each as you want. Every check at a given step must use the same row. A later step must preserve every earlier row ending and count ending.

**These observations decide existence for every candidate exponent if and only if k is 0 or 1.** For every k ≥ 2, infinitely many impossible exponents pass every finite precision in every chosen base together. They can even be taken in a single arithmetic progression. [Precise statement](EveryMenu.lean) · [Uneven schedules](Schedules.lean).

This is a statement about the information furnished by successful congruence tests. If the same *natural number n* has to work at every depth, equality follows. Even keeping the row within some fixed finite range at arbitrarily large depths is enough. [The difference in quantifiers](Tether.lean).

## Try the seventh and eighth meters

1. Leave the allowance at 18. The proposed count is 2⁴⁰⁶⁸. Choose one digit, then 42. Change bases and watch the earlier digits stay put.
2. Open **Inspect this row**. The actual count is bigger than the target. All these readings belong to one row at this depth. A finer request can use a larger row.
3. Uncover base 67. The target needs digit **24**. No row gives it. That single observation rejects the target outright.
4. Try any of the seven allowances. The shared construction works for every exponent of the form b = 2k + 4,032 + 5,544j, j ≥ 0. The screen displays j = 0.

| Allowance k | First displayed exponent | Missing digit at 67 |
| ---: | ---: | ---: |
| 14 | 4,060 | 65 |
| 16 | 4,064 | 35 |
| 18 | 4,068 | 24 |
| 20 | 4,072 | 49 |
| 22 | 4,076 | 47 |
| 24 | 4,080 | 15 |
| 26 | 4,084 | 39 |

The first seven bases are 2, 17, 19, 29, 37, 43 and 113. [SevenBases](SevenBases.lean) and [Schedules](Schedules.lean) cover the infinite families. Adding 67 settles these examples. The enlarged set is finite, so the general theorem applies to it too, with potentially different exponents.

## What kind of evidence works?

**One more bit** asks about a particular supplied row. Even its low digits and the low digits of every future count can agree with those of a real hit. When the target fits inside the visible width, one bit saying whether the actual count spills beyond that width settles equality. Two possible side labels are necessary in the worst case at a realizable target. [Proof](HighBit.lean).

**A quiet digit** compares two mechanisms at the same step. At 18 swaps, every exponent passes modulo 19, but 352 fails at the third digit. At 22 swaps in base 29, four row addresses lose the second digit. Three give translated squares. The fourth recovers the full range on the next digit and keeps it. [Address rules](Recovery.lean) · [Examples](OneMoreChoice.lean).

## Unresolved

The general existence of misleading progressions uses the earlier finiteness theorem. It gives no effective last hit. The seven explicit progressions have separate exclusions modulo 67. The exact hit lists at 16, 18 and larger even allowances remain open, as does uniform uniqueness at odd allowances from five up.
