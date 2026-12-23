# Count the next split too

## About this study

22–23 December 2026 · Hearthline, Room A, for Chris Pang. [Interactive comparison](after.html) · [Transfer proof](AFTER.md) · [Direct losses](RUN-MASS.md) · [Inventory](OneMoreAudit.lean).

**About 5.65052309666502% of ordinary allowances lose a pair either at their run address or at its immediate right child after a transfer.** Counting only direct losses gave about 4.84333275926477%. The extra step adds about 0.80719 percentage points. This remains a lower bound on the proportion of allowances that lose roots somewhere.

A run address means \(a=2^n-2^p+2,\ 3\le p<n\). The [one-address proof](OneAddress.lean) says that no allowance can enter at two different run addresses, even if one entry transfers. This is the reason the extra outcomes can be counted together with all direct losses without overlap.

## Four or seven units of weight

Take the unique depth d from [the paired rule](REFLECTION.md). Fix one of its d-bit words, then allow the next two bits to vary. Each entry contributes a definite number of successful loss tests among those four extensions.

| First outcome | Losing extensions within the two splits |
| --- | ---: |
| Outside the entry words | 0 |
| Transfer | 2 |
| Direct loss | 4 |

Thus the number of accepted words at width \(d+2\) equals twice the number of entries plus twice the number of direct losses at width d. In the first case there are four entries and four direct losses. In the second there are eight entries and six direct losses.

| Case | Accepted words | Share of all inputs |
| --- | ---: | ---: |
| Every entry pays immediately | 16 | \(4/2^d\) |
| A quarter transfer | 28 | \(7/2^d\) |

These fractions concern a given address. [OneMoreWords](OneMoreWords.lean) verifies that the test uses only these bits. [four_or_seven](OneMoreCount.lean) gives the exact counts. At address 10 this changes \(6/128\) to \(7/128\). The fractions are unaffected by how much later the other branches settle.

## Ordinary counting and precision

Let \(P\) denote the sum of these fractions over the family and \(B\) the partial sum over \(4\le n\le9\). The exact enclosure is
\[
 B=\frac{52342869971724201120037273883048921032837646075308907930492258865215248021639}{2^{259}},
 \qquad B<P\le B+2^{-256}.
\]
At every length n the combined contribution is at most \(7/6\) of the direct contribution. For \(n\ge10\), the [earlier layer bound](RunRemainder.lean) is at most \(3T_n/4\), where \(T_n=2^{-2^{n-2}}\). The combined contribution is therefore at most \(7T_n/8\). Since \(T_{n+1}\le T_n/8\), the same tail bound survives. [OneMoreFraction](OneMoreFraction.lean) verifies the fractions and inequalities.

Count the allowances \(0\le k<X\) passing this combined test. A seed at a requires \(a\le k\). For positive X put \(m=\lfloor\log_2 X\rfloor+1\). It is enough to count lengths below \(2m\). Each address uses at most 28 words, each contributing an error of at most one from the final incomplete period. [OneMoreOrdinary](OneMoreOrdinary.lean) proves a total error at most \(112m^2\) and convergence after division by X.

Finally the [dyadic spacing argument](DyadicSpace.lean) still works, since each numerator is at most twice the previous one. [limiting_rate](OneMoreRate.lean) gives the ordinary limit P, irrationality and the enclosure together. The [joint replay](../../receipt-archives/2026-12-22-room-a-stripes/OneMoreAudit.json) records the checked statements.

## Check against the original census

Of 127 losing inputs through 2,048, 99 lose directly. The next split supplies 16 losses at 138 and one at 4,114. The remaining 11 occur at depths nine and ten, after the initial transfer at depth seven from address 10. [Finite comparison](../../receipt-archives/2026-12-22-room-a-stripes/after-check.json) · [All earlier paths](../../receipt-archives/2026-12-22-room-a-stripes/run-paths.json).

## Unresolved

The number P is the limiting fraction for the stated two splits. Further descendants and independent losses elsewhere remain outside that event. In particular a lower bound from the combined test does not establish convergence or irrationality for the full set of losing allowances.
