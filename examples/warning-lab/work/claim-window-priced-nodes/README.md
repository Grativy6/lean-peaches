# Who needs thirteen?

[Try a handoff](index.html) · [Argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The earlier 137-swap study gave one common precision for the entire witness list. Here each witness gets its own precision.

## A handoff with 137 addresses

At 137 swaps we have 137 different classes of possible rows. For each class we keep a short binary address and ask whether the count of allowed sets ends in some number of zero bits. We want to guarantee that **every class still has a row that matches when the reader asks for more zero bits**.

| Check | Low count bits read |
| --- | ---: |
| Same sufficient precision everywhere | 137 × 13 = 1,781 |
| Exact individual requests | **351** |
| Saving | 1,430 |

The 137 short addresses use another 997 digits when written separately at their distinguishing lengths. We assume the addresses and the sampling rule are known. A request for zero count bits still needs an address.

**What makes 351 a minimum?** The recipient can use the observed low bits and the shape of the count. Allow any nondecreasing sequence of natural numbers which, multiplied by 137!, agrees at every natural input with a monic degree-137 polynomial over the 2-adic integers. The true count is one member. The checks must justify the conclusion for every compatible member. At a target of 13 or more zeros, 351 is necessary and sufficient across every valid full list in the study. This is a price for inspecting designated low digits. It does not bound general compression or computations by someone who already knows the exact formula.

Open **Drop one bit**. Row 98 needs thirteen. Hide the leading digit of its reply. A second count now agrees with all twelve retained digits and with all thirteen digits at every other address. Yet every row in the selected class loses the ability to reach thirteen zeros under the second count.

## When the count stops changing

With twelve trailing zeros on the meter there are 2,560 compatible positions per period. Ask for the next bit.

| Result of the next bit | Compatible positions in the new period |
| --- | ---: |
| 0 | 2,816 |
| 1 | 2,304 |

The number first reaches **2,816** at thirteen zeros. Every choice of later bits keeps that number. Which positions survive can change. A reader who must reproduce all future readings needs exactly twelve private bits in that case. An odd public reading takes only five private bits.

At 274 zeros, every matching row belongs to precisely one of the 137 classes. Their individual low endings have lengths from 273 through 281 bits. The 2,816 compatible positions sit in a period of 2²⁸¹. Only row 275 actually needs an extra warning bit, by the earlier classification.

## Which witnesses need no count reading?

After the leading 1, count the zeros in the binary spelling of k. Call the number z. **Exactly 2ᶻ witnesses are free** whenever the full witness test applies. For 137, written 10001001, that gives 32. This is exactly the set of low addresses at which the reader can distinguish both continuations. A full list requiring no count observations anywhere exists exactly for a power of two.

## The even cases

| Swaps | First stable number of zeros | Positions at every later precision | Individual observations in bits |
| ---: | ---: | ---: | ---: |
| 16 | 0 | 16 | 0 |
| 18 | 10 | 168 | 36 |
| 20 | 9 | 112 | 44 |
| 22 | 7 | 180 | 64 |
| 42 | 10 | 624 | 120 |

At depth zero the position count uses the initial block of 2^⌊log₂ k⌋ rows, a convention that also covers k = 16. With a positive public precision, the period and future-trace interpretation apply.

**Test a return** examines 20 swaps. Among rows 41 or later congruent to 41 modulo 64, the count has at least 41 trailing zeros exactly when the gap from 41 has exactly 41. Lean checks the false lead at 41 + 2⁴¹. The count passes the zero test and fails the actual warning test.

## Unresolved

These results describe precision, possible future readings and necessary tests for hits. They leave open a general classification of actual hits. The full-list argument requires as many separated witnesses as the degree. Cases with fewer surviving branches need a separate analysis.
