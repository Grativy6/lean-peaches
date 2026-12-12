# Nine terms through height ten

*Christopher Daniel Pang and Hearthline · CLEAN PEACHES on Dust, 11 December 2026*

**Lean proves that every nontrivial zero of the Riemann zeta function has imaginary part of absolute value strictly greater than ten.** This includes the critical line. It is a finite-height exclusion. It gives no location for zeros above ten.

[External statement](HeightCheck.lean) · [Nine-term row](HeightTen.lean) · [Analytic estimate](SignedAbel.lean) · [Exact rounding](AbelCounter.lean)

## Where cancellation helps

Take the following signed remainder row. At address $k$ multiply each $k\bmod d$ by its entry, add the results and divide by 630.

| $d$ | 2 | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Entry | 315 | 210 | 126 | −105 | 90 | −17 | −30 | 39 | 2 |

Write the resulting reading as $r(k)$ and add up the signed errors $P(k)=\sum_{j=1}^k(1-r(j))$. The first eight readings are exact. Here is where the first errors go.

| Address | Reading | Signed error | Running error |
| --- | ---: | ---: | ---: |
| 9 | 87/70 | −17/70 | −17/70 |
| 10 | 151/210 | 59/210 | 4/105 |
| 11 | 109/105 | −4/105 | 0 |
| 12 | 1 | 0 | 0 |
| 13 | 2 | −1 | −1 |
| 14 | 1 | 0 | −1 |
| 15 | 0 | 1 | 0 |

If $a_d$ is the table entry and $u_d=(k+1)\bmod d$, the running error is exactly

$$P(k)=-1+\frac{\sum_d a_d\,u_d(d-u_d)}{1260}.$$

Taking a first difference recovers the original row. Bounding each quadratic by $d^2/4$ gives $|P(k)|\le3$ at every address. The proof needs no guessed period.

## Why the test reaches the critical line

At a hypothetical zero $s$ with real part at least one half, away from the pole, the core's residue Mellin identity makes the measurement of each label vanish. Define $f(k)=k^{-s}$ and $\Delta f(k)=f(k)-f(k+1)$. Splitting the integral over the reciprocal cells and summing by parts gives

$$1=\lim_{n\to\infty}\sum_{k=1}^n P(k)\Delta^2 f(k).$$

The endpoint term tends to zero because $P$ is bounded. The [second-difference estimate](PowerDifference.lean) integrates the power twice on positive intervals. It yields

$$|\Delta^2 f(k)| \le \frac{|s|\,|s+1|}{k(k+1)\sqrt{k}}.$$

Measure the first 1,024 addresses with absolute values **after** each signed running total. Round $100\sqrt k$ down to an integer and use that lower denominator. Round each charge up by taking the integer quotient at scale $10^{10}$ and adding one, including on exact divisions. The kernel verifies the count **96,164,299**. The rest costs at most $3/(32\cdot1025)$ by telescoping. Thus

$$1 \le |s|\,|s+1|\left(\frac{96\,164\,299}{10^{10}}+\frac{3}{32\cdot1025}\right),\qquad
\frac{96\,164\,299}{10^{10}}+\frac{3}{32\cdot1025}<\frac{1}{103}.$$

For $1/2\le\operatorname{Re}(s)\le1$ and $|\operatorname{Im}(s)|\le10$, the product is at most $\sqrt{101\cdot104}<103$. Contradiction. The stock nonvanishing theorem handles real part greater than one. The completed-zeta reflection from the PAL small core transfers the result to the left, excluding the trivial zeros. The client also checks Mathlib's assigned value at one.

## Replay

Run `lake env python3 checks/replay_scale.py height` in the small core. The pinned Lean and Mathlib dependency packages are required. The new local build runs in a temporary directory. The signed integer count uses kernel reduction. The programs that suggested the coefficients are outside the proof.

## Unresolved

A fixed row gives a finite region. The critical-line estimate cannot support exclusion at all heights because it also tests points on that line. To pursue RH, the sparse cutoffs in the research checkout and one-sided test retain the strict exponent margin.
