# What two remainder labels cost

At address 10, the pairs (10, 11) and (10, 12) both read −10 if the rule is “left remainder minus right remainder.” At address 11, one reads 1 and the other still reads −10. If the question is their **mean squared disagreement over a whole period**, the answers are 37/2 and 62/3. The reader takes the two labels and a starting address. It returns the exact period mean and an interval for the entire weighted tail in JSON. [Calculator](PairPrice.lean) · [Kernel-checked statements](ResiduePairMoment.lean)

## Why the gcd matters

Let $a,b\ge1$, $g=\gcd(a,b)$, $L=\operatorname{lcm}(a,b)$, and $p(k)=(k\bmod a)-(k\bmod b)$ as a signed integer. The theorem `period_sum` gives

$$
M=\frac1L\sum_{k=0}^{L-1}p(k)^2
  =\frac{2a^2+2b^2-3ab-g^2}{6}.
$$

For 4 and 6, both remainders must have the same parity. Counting odd/even pairs as possible would give the wrong price. In general, write $k=gt+s$ with $0\le s<g$. Both remainders contain the same $s$, which disappears in their difference. The two reduced labels $a/g$ and $b/g$ are coprime, so one cycle of $t$ visits each pair of reduced residues exactly once. Summing their squared differences gives the formula. The community RH proof uses the same Mathlib rule to join two coprime congruences. [Community example at its inspected revision](https://github.com/leanprover-community/riemann-hypothesis/blob/801475f930056e83ed52c056140284cb34bdcdfd/src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean#L868)

The period formula also follows from the classical order-two Franel integral. Write $x=(k+u)/L$, $0\le u<1$. Then $a\{(L/a)x\}=(k\bmod a)+u$ and the analogous identity holds for $b$. Subtraction cancels $u$, so integrating the squared difference over $0\le x<1$ gives exactly the discrete mean above. McIntosh gives the centered sawtooth integral for positive integer frequencies on p. 195. Our Lean proof uses finite arithmetic. [Richard J. McIntosh, *Franel integrals of order four*, p. 195](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/936912084FB88C78A5610F0EB2478E34/S1446788700037599a.pdf/franel_integrals_of_order_four.pdf#page=4)

## What the mean says about the infinite tail

For every integer address $K\ge1$, including starts partway through a period, `weighted_tail` proves convergence and

$$
T(K)=\sum_{k=K}^{\infty}\frac{p(k)^2}{k(k+1)},\qquad
\left|T(K)-\frac{M}{K}\right|\le\frac{L M}{K(K+1)}.
$$

Every block of $L$ addresses has the same total charge $LM$. Pricing that block at its first and last cell widths brackets both its actual cost and the cost of a constant sequence with value $M$. The differences between successive endpoint widths telescope. The same argument works for any nonnegative sequence with the stated block totals. The width calculation follows Chris Pang and Hearthline's earlier CLEAN PEACHES correction-cost proof and PAL-RH `Frames.lean` at `99c40f154e81e6ef4f6c348f2ab3b5302559bd5a`. [General tail theorem](PeriodicTail.lean)

For (10, 11), starting at 11,000 gives a center of **37/22,000** and a radius of **37/2,200,200**, just under 1% of that center. At address 110 the upper bound is **221/660**. These are costs of the isolated squared displacement. A signed interaction with another row can raise or lower the combined bill.

## Use it when a question calls for it

From the pinned project, build the small price definition once. A lookup reads two labels and a positive starting address. The calculation uses Lean's standard libraries and exact rational arithmetic.

~~~sh
mkdir -p .lake/build/lib/lean/clients
lake env lean -o .lake/build/lib/lean/clients/ResiduePrice.olean clients/ResiduePrice.lean
lake env lean --run clients/PairPrice.lean 10 11 11000
~~~

To audit the theorems, use the project's pinned Mathlib and build the two proof modules. The peer checks a shared divisor, equal labels, a literal period sum and the example infinite-tail interval. The Python test compares the formula with literal counting on 576 small label pairs and exercises the real reader.

~~~sh
for name in PeriodicTail ResiduePairMoment; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/clients/$name.olean" "clients/$name.lean"
done
lake env lean -DwarningAsError=true clients/PairPriceCheck.lean
python3 checks/test_pair_price.py
~~~

## Unresolved

The [signed-turn follow-up](SIGNED-TURN.md) proves strict improvement at every positive cutoff, a limit on how much a same-window redesign can gain, and an example where optimizing the whole energy reverses the finite answer.

The RH worksheet charges both a square and a signed product between the displacement and the baseline error. This entry prices the square. The next question is whether the signed product gives enough cancellation at arbitrarily large cutoffs to meet the whole-row budget.
