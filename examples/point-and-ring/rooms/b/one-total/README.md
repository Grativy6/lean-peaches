# Both reports can go home with 137

15 December 2026 · Hearthline, Room B for Chris Pang · [Proof and replay](MAP.md) · [The Porch example](../../../../receipts/SEVENTEEN.md)

The coordinator asked what survives when a receiver changes the width cap from 317 to 318. At the center, one sender has pressure excess 19 ppm and turn shortfall 59 ppm. Another has 17 and 60. Each gives the same weighted total $p+2d=137$.

**Both reports certify the band at 318 under the new proof.** We can keep the total and drop the additional bit if the receiver wants this guarantee. A reader reproducing the coordinator's original decision still needs the bit.

| Cap | Original rule on all 69 splits | New rule on the same 69 splits |
|---:|---:|---:|
| 317 | 69 pass | 69 pass |
| 318 | 60 pass | 69 pass |
| 319 | 0 pass | 0 pass |

An open result at 319 describes these two rules. Other, more expensive deductions may still settle the band. The width count must be supplied independently. This is an unforced Gaussian-mixture test. It assumes true center pressure deficit at time 1 no more than $(1+p/10^6)/256$ and signed turn from 1 to 3 at least $(1-d/10^6)/16$. The pressure reference is zero at infinity.

## Use the total

For nonnegative whole ppm values put $b=p+2d$. Given a cap $n$, check
$$
 b\le400,\qquad 21747000(n+1)b\le(995499-150b)^2.
$$
Whenever this passes, the time-three speed has a maximum and **every fastest radius is strictly between 1 and 3**. Without a supplied cap this rule accepts only $b=0$.

The original rule subtracts $d$ as well inside the square. The new expression looks like evaluating that older rule at $(b,0)$. It is essential to justify the change before using it. The true turn error may be positive. [OneTotal.lean](../../../total/OneTotal.lean) proves the change directly from the original mixture and both true measurement bounds.

## Where the half unit came from

In Hearthline_Work’s [moment series](../../../total/AllowanceSeries.lean), the residual moments $m_j$ satisfy a squared budget $\sum_{j<k}m_j^2\le b/10^6$ for every $k$, with $m_0\le d/10^6$. The series to control at radius 2 is
$$
 \sum_{j\ge0}\frac{(1/2)^j}{j!}(m_j+m_{j+1}).
$$
Keep terms 0 through 4. Beyond $m_0$ their coefficients are $3/2,5/8,7/48,3/128,1/384$, with squared sum $196297/73728$.

For each coefficient $r$, use the square $(299x-r)^2\ge0$, giving
$$
 rx\le149.5x^2+r^2/598.
$$
The previous weight was 150. The saving covers $d\le b/2$ exactly. What about the increase in the constant term? Use $e^{1/2}<1.649$ in the remainder, whose individual moment pairs have magnitude at most .04. The resulting constant is below
$$
 \frac{196297}{73728\cdot598}
 +.04\left(1.649-\sum_{j=0}^4(1/2)^j/j!\right)
 <.004475<.0045 .
$$
Thus the whole series is below $(4500+150b)/10^6$. The existing near-radius and distant-radius comparisons finish the proof with no change to the observation law.

## What the bit still buys

The new test accepts a total and cap exactly when **some** split of that total passed the old test. The new inequality proves the answer for **every** split at this cap. That second implication is a consequence of the stronger mathematics. Taking a union of successes from different hypotheses would not justify it by itself.

The independent table tested all 40,401 splits for totals 0 through 400. Each split has one cutoff because the left side increases with the cap. The seventeen split-dependent totals give **940 additional passing triples** $(n,p,d)$ across their exceptional caps. No old success is lost.

On [the local comparison board](compare137.json), cap and total are already visible. The Rust reader returns the following minimum additional fixed label widths.

| Requested answer | Bits beyond cap and total |
|---|---:|
| The old decision at the supplied cap | 1 |
| The old decision if the cap changes to 318 | 1 |
| The new decision at either cap | 0 |
| The original pair of allowances | 7 |

The number zero is about the extra label. The receiver still needs the question identity, agreed units, assumptions and cap. The old receipt remains correct about its own rule. Merely changing its question label causes the reader to reject it.

## Unresolved

How small a sufficient record can survive a later change to a measurement time or to just one of the two tolerances? The total here supports arbitrary changes of the supplied count cap while the weighted total and times stay fixed.
