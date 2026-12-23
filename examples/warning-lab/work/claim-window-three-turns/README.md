# Three paths to no

[Follow copy 18](index.html) · [Try copy 17](index.html#pair) · [Inspect a common record](index.html#inspect) · [Proof in words](ARGUMENT.md) · [Lean map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The swap allowance is **16**. The number 71 is where we end a least common multiple.

## One more prime

There are \(n\) labeled runs. Give each subset of at most sixteen changes a distinct fixed-width name. If larger subsets exist, give them one shared overflow warning. The warning costs one more bit exactly when \(n>16\) and

$$ S(n)=\sum_{j=0}^{16}\binom nj=2^b. $$

We can compare the two sides modulo primes above 16. Each prime asks one question about the **same** n and b. A mismatch rules the equality out. A pass tells us what remains possible.

Put \(M_i=\operatorname{lcm}(1,\dots,i)\). The label is the remainder \(b\bmod M_i\). For every i from **71 through 82**, Lean proved that the smallest cutoff Q for which all the prime tests through Q force the label into \(0,\ldots,16,32\) is **11,503**.

For \(i=71\), there are exactly nineteen labels through 11,502. One incorrect record passes all 1,381 tests. The next prime removes the extra label and leaves exactly eighteen. The previous construction used a prime as large as 12,497. It missed a way to use a shorter test.

## What the earlier passes tell us

Write \(P=M_{70}\) and \(M=71P\). The extra label starts at 16 and adds 18 copies of P. Call it z. An exponent with that label has the form \(b=z+Mj\). The power modulo 11,503 repeats after three steps. Call \(j\bmod 3\) the turn.

Suppose we know only z, the cutoff and the fact that every test through that cutoff passed.

| Last allowed test Q | Possible power remainders at 11,503 | Extra bits to name one |
| --- | --- | ---: |
| 0–162 | 10,441 · 2,387 · 10,178 | 2 |
| 163–1,620 | 10,441 · 10,178 | 1 |
| 1,621–11,502 | 10,441 | 0 |
| 11,503 and above | No matching record | No input |

All three values miss the count image at 11,503. So if that table is available, **we can reject the label without learning which of the three answers it would give.** Identifying the answer and deciding whether it could work have different information costs.

## The copy next door

Try the separate two-prime experiment with the neighboring label \(16+17P\). Hold the run count fixed at **11,505,874**.

| Prime | Actual count remainder | Turn 0 needs | Turn 1 needs | Turn 2 needs |
| ---: | ---: | ---: | ---: | ---: |
| 1,621 | 696 | 920 | 5 | **696** |
| 11,503 | 7,395 | **7,395** | 1,543 | 2,565 |

Choose the turns separately and both checks go green. Require one exponent and no choice works. Lean proves something stronger. Even allowing the prime tests to select different rows cannot help. Across every row, the first test needs turn 2 and the second permits only turn 0 or 1.

Here is the distinction worth carrying into a handoff. **Each test had a witness. They could not have witnessed the same exponent.**

## Unresolved

The cutoff classifies what the prime readings establish. It does not settle the existence of a later genuine warning-bit hit at sixteen swaps. The copy 17 example compares two tests in isolation. Copy 18 is the extra label that survives the full prefix.
