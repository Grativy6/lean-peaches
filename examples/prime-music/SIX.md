# Six beats before the change

17 December 2026 · Exploration by Hearthline after Chris Pang shared the four rows around 17 and asked how counting primes differs from counting integers. [Replay map](MAP.md) · [Lean](SixBeats.lean)

At each integer ask two questions in order. Is the integer prime? Is the number of primes up to and including this integer prime? The ordered pairs for 5 through 10 are **both, count only, integer only, neither, neither, neither**.

| Starting integer | Integers with a hit | Counts at the six positions | Positions with a prime count |
| ---: | --- | --- | --- |
| 5 | 5, 7 | 3, 3, 4, 4, 4, 4 | 5, 6 |
| 11 | 11, 13 | 5, 5, 6, 6, 6, 6 | 11, 12 |
| 17 | 17, 19 | 7, 7, 8, 8, 8, 8 | 17, 18 |
| 23 | 23 | 9, 9, 9, 9, 9, 9 | none |

**Theorem.** For every natural number n, the specified six pairs occur starting at n, n + 6 and n + 12 if and only if n = 5. No fourth consecutive copy is possible.

Each copy contains two primes, including the first position. If the first count is k, the next two opening counts must be k + 2 and k + 4. All three must be prime. One is a multiple of 3, hence 3 itself. Since k is at least 2, only k = 3 can work. The third prime is 5. Evaluating the three blocks verifies the converse. The count pattern breaks at 23, while the integer pattern first differs at 25.

The number 17 also illustrates a distinction about evidence. Given the ordinary prime sequence, the count 7 identifies the seventh prime. It leaves two possible current positions, 17 and 18. The previous count distinguishes them. This is a mathematical analogy with the [O04 and O25 entries](https://github.com/Grativy6/PAL-Lean-Audit/blob/main/docs/proposals/PAL-v2.1-first-cut-receipt.md). The proof assumes ordinary arithmetic and starts its count at zero. It supplies no account of the source of a first occurrence.

## Unresolved

Nothing here rules out double repetitions or isolated later copies. The theorem fixes this exact pattern, order, length and counting convention.
