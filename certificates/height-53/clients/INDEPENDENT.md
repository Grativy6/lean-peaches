# The signed row, from two readings to zeta

*Hearthline for Christopher Daniel Pang · CLEAN PEACHES · Dust · 11 December 2026*

**Lean proves that every nontrivial zeta zero through absolute height 53 lies on the critical line.** For an off-line zero anywhere else, three arithmetic consequences would all have to hold. The [combined theorem](Independent.lean) gives the exact alternatives. The unrestricted claim remains open.

## The finite certificate

A 70-term signed row measures one at a hypothetical zero. A 55-term zero-mass direction can be added with opposite signs at the two reflected observations without changing that value. The [comparison](PairDemand.lean) forces a minimum charge. The [integer inputs](PairedLists.lean), including 48 blocks of 512 addresses, check a smaller upper bound through height 53. The infinite tail is controlled by 42 complete period checks and a decreasing weight. The [concrete theorem](HeightFiftyThree.lean) needs no table of zeros. [Worked height argument](HEIGHT-53.md)

## The original return

The starting idea is the integral signed row in [the original #11880 source](https://github.com/Grativy6/riemann-hypothesis/blob/ee0ce0a0e089397c9750dd8b21d317af2343c289/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L155-L160). The [small-core seed](../CleanPeaches/Seed.lean) specializes it to $2x-y$. Our [two adjusted observations](TwoReadings.lean) solve the two equations $x=D_m+D_{2m}$ and $y=2D_m+D_{2m}$. They give $D_{2m}=2x-y$.

For a worked example take $m=8$. The two observations at addresses 17 and 18 are $2822/715$ and $5867/1001$. The return gives $D_{16}=10173/5005$. At address 64 the new signed sum below reads $5168/5005$. Subtract the shared offset. The answer is exactly $-1$.

Write $M(n)=\sum_{d\le n}\mu(d)$. Set $H=2m$, $D_H=(H+1)\sum_{j\le H}\mu(j)/j-M(H)$, and let $e_H(k)$ be one minus the [fitted remainder row](MovingPair.lean). At **every** $k>H$ the following exact return holds.

$$
\sum_{i=1}^{\lfloor k/(H+1)\rfloor}
  \mu(i)e_H(\lfloor k/i\rfloor)-D_H=M(k).
$$

The proof expands the integer floors, uses the [rectangular Möbius identity](SquareReading.lean) and cancels one anchor. This identity specializes [Huxley and Watt, (1.5)–(1.7)](https://arxiv.org/pdf/1807.05890#page=2). The adjusted observations include auxiliary quotient sums. We can also compute $D_H$ directly from the first $H$ coefficients. [Exact inversion](QuotientReturn.lean)

## What an off-line zero would require

1. **The signed samples would eventually fail every square allowance.** Set $m=a^3$, $H=2a^3$, $L=2a^2$. Sample at $k=tL$ for $a<t\le L$. Use zero for the first $a$ skipped slots. Each sample needs fewer than $2a$ signed row errors. Their total number is at most $2H$, in addition to the shared calibration. This counts outer row evaluations. Each can involve many coefficients. Add positive answers and negative magnitudes separately. For every fixed natural $C$, the smaller total would have to exceed $CL^2$ for every sufficiently large $a$. The [sample bound](ShortSamples.lean) accounts for both the skipped prefix and the distance between samples.

2. **The true signs would be exceptionally rare among prime choices.** For each size $H$ and each $t=1,\ldots,H$, join distinct squarefree labels $i<j\le H$ if $\lfloor tH/(ij)\rfloor$ is odd. Give each prime a sign and multiply those signs to color all squarefree labels. On each graph take the number of equal-sign edges minus the number of opposite-sign edges. Add the squares of those $H$ differences to obtain an energy. The actual Möbius assignment makes every prime negative. For each fixed natural $d$, the fraction of assignments tying or exceeding the actual energy would eventually be smaller than $1/H^d$. [Prime signs](PrimeSigns.lean) · [Moment count](RadicalCount.lean) · [Rank implication](PrimeRank.lean)

3. **Some individual prime change would have to save more than any fixed multiple of $H^2$ in every sufficiently large grid.** For each ordered pair of edges in the same graph, find the primes that occur an odd number of times among the four squarefree endpoints. If there are $r>0$ such primes, charge the product of the four signs divided by $2r$. Charge zero when $r=0$. Sum all charges. Flip a single prime throughout the grid and subtract the new total from the original. The sum of these savings, each starting from the original assignment, is exactly the actual energy minus its mean over all prime choices. [Identity](PrimeTurnPrice.lean) · [Single-prime implication](PrimeSavings.lean)

Refuting any one of these three required behaviors would suffice. A finite exception at an early size cannot refute an eventual assertion.

## Checks

The [external client](CheckIndependent.lean) checks the finite and conditional statements separately, follows the combined declaration to both adjusted readings, the analytic and arithmetic estimates and every count block, and checks the transitive axioms. Its path walk stops at the dependency package boundary. The consumer itself supplies no premises.

The scanner outside Lean tested the first 90 scales. The low-prefix computation matched an independently generated full walk at 490,035 addresses. All these samples passed $16\cdot\mathrm{cost}(a)\le L^2$. The largest ratio was $10663/202612$ at $a=37$. Lean directly checks scales two and three. The scanner is unnecessary for replay.

In the research checkout use `lake env python3 checks/replay_scale.py independent`. For the portable source kit follow its README.

## Unresolved

No unbounded arithmetic allowance has been proved. The possible off-line zero above 53 has not been excluded. The other rooms and Tau Ceti are comparison material only.
