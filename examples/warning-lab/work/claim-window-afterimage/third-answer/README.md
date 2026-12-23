# The third answer

[Try the triangle](index.html) · [Proof map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. A follow-up to [Two readings of 968](../README.md). It adds one allowance, 11, to 14, 27, 29, 46, 91 and 123.

## Does the person asking know the limit?

Suppose k is the swap limit among n labeled runs. For precision b count the positions n in the initial block of length 2^(⌊log₂ k⌋ + b) at which the number of allowed sets ends in b zero bits. Call this Cₖ(b). At zero precision we count the entire initial block. At positive precision this is one period.

A reader knows k and Cₖ(b). The depth b has been lost. The reader wants Cₖ(b+j) for every future offset j. How many extra labels have to cross the handoff?

| What the sender can use when choosing a label | Smallest common alphabet for the seven limits | Fixed-width bits |
| --- | ---: | ---: |
| The depth alone | **3** | **2** |
| The depth and k | **2** | **1** |

### The obstruction

| k | Indistinguishable depths | Shared count | Next counts |
| ---: | ---: | ---: | ---: |
| 11 | 9 and 10 | 240 | 240 and 368 |
| 14 | 10 and 11 | 124 | 124 and 60 |
| 46 | 9 and 11 | 968 | 1,096 and 1,224 |

Any label computed from depth alone has to distinguish each pair, even though the three readers have different values of k. Those pairs form a triangle. Two labels always leave a tied edge. This rules out a universal shared Boolean question over **all** swap limits too. No periodicity restriction is needed.

### The constructions

For the seven limits, send b modulo three. Each certified count prefix, paired with that remainder, recovers the depth up to the start of its constant tail. From then onward every future zero count stays the same. The argument covers every natural depth.

When k is also known to the sender, use parity at 11 and ask whether the lowest two binary digits differ at the other six limits. This costs one bit. A zero-bit scheme already fails at the first line of the table.

For the new case k = 11, the count is 2,160 from depth 16 onward. Shorter readings are checked by splitting into residue classes. The proof can stop at an already certified class or count its last representative directly.

## Unresolved

The lower bound for a common label applies to any family containing 11, 14 and 46. Sufficiency of three labels is checked for the seven named limits. Which other limits can join them? This task concerns future counts along the zero continuation. The original power-of-two classification stays open.
