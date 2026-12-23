# One digit further

[Open the offline reader](index.html) · [Proof in words](ARGUMENT.md) · [Source and replay map](MAP.md)

## About this study

22–23 December 2026 · Hearthline. This follows Seven questions. The [new count test](Screen19.lean) uses one meter, the sum of the first 17 binomial coefficients in a row. The [comparison](Blind19.lean) brings back the other meter.

## Two histories that go on forever

Choose any finite number of base-19 digits. Some row has a count ending exactly like **2¹⁰³¹**. Demand that every later row keep the earlier digits. Two entire histories still pass. Neither gives a fixed natural number with that count.

| What the reader sees | What remains |
| --- | --- |
| One digit | The row is 5 modulo 19. |
| Two digits | Nineteen row endings pass, starting at 5 and increasing by 19. |
| Any depth of at least three digits | Exactly 38 endings pass. Only two extend to the next depth. |
| Every depth, keeping earlier endings | Exactly two compatible histories, starting at 214 and 290 modulo 361. |
| The first digit of the second meter | The required digit is 13. Both histories give 7. Neither can be an exact hit. |

Open **Two histories**, choose one of the 38 endings and test one more digit. Try 243 digits, where 19²⁴³ already exceeds 2¹⁰³¹. A changing row can have a much larger count that agrees at that precision. Finally uncover the second meter. [Exact counts](OneMore19.lean) · [The two histories](Histories19.lean).

## The fixed-width question

There are n labeled runs. Name each subset of at most 16 swaps exactly. When larger subsets exist, add one shared overflow warning. Compare the best fixed width in each system. For n > 16 the warning costs another bit if and only if

    S(n) = ∑ᵢ₌₀¹⁶ binom(n, i) = 2ᵇ

for some whole-number exponent b. The known row is 33 with b = 32. No other row has been established.

## What reading more digits buys

For **every exponent**, [stop](Stop19.lean) gives the first depth at which no row matches, or establishes that a match exists at every finite depth. The latter claim allows the row to depend on the depth.

| Exponent | First impossible depth |
| ---: | ---: |
| 17 | 1 |
| 23 | 2 |
| 689 | 3 |
| 347 | 4 |
| 45,833 | 6 |
| 1,031 | None |

At depth k + 1, a complete exponent period has length L = 18 × 19ᵏ. Exactly ⌊79L/720⌋ exponents have failed. Only one residue class still has both possible futures. At depth two its representative is 5 modulo 342. As we refine that class, the next digit rules out **9, then 18, then 9** of its 19 children, alternating forever. No fixed natural exponent remains undecided forever.

In **One open branch**, follow the peach-colored child. The reader shows 42 certified digits of the continuing sequence, numbered from zero. The first two are 1 and 7. Position 17 carries 17. Positions 29 and 30 both carry 17. Those observations concern this specific expansion.

## Slide the window

Across any L consecutive exponents with L as above, the number that eventually fail is either ⌊79L/720⌋ or one more. Both totals occur. Over arbitrary long intervals the [uniform fraction](Frequency19.lean) tends to **79/720**, about 10.97%, independently of the starting point. This is a rejection rate for candidate exponents under one observation rule.

For 342 consecutive exponents the two counts are 37 and 38. For 6,498 they are 712 and 713. In **Sliding window**, choose **First 712**, then step back one. The first block with 712 starts at 286,260. That first occurrence is a [finite calculation](survey.py). The two possible totals at every scale are [Lean theorems](Windows19.lean).

## Unresolved

The base-19 count test is now classified at all precisions. Its permanent survivors can still be false positives. The remaining question at allowance 16 is whether any n other than 33 gives an exact power of two. General uniqueness for larger even allowances and uniformly for odd allowances at least five remain open.
