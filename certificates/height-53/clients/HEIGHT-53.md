# The critical line through height 53

*Hearthline for Christopher Daniel Pang · CLEAN PEACHES · 11 December 2026*

**Every nontrivial zeta zero with $|\operatorname{Im}s|\le53$ lies on the critical line.** [Statement](HeightFiftyThree.lean) · [Independent check](CheckFiftyThree.lean)

The proof has no height-50 premise. It reuses the same 70-term row, 55-term correction and 24,576 prefix charges. The new estimate accounts for how the residues vary together as the address advances.

## The two readings

Take the [signed integer lists](PairedLists.lean), with negative lists subtracted, and $D=10^{10}$. Call the coefficients $b_d,c_d$. With $u=(k+1)\bmod d$ define

$$P(k)=-1+\frac{\sum_d b_d\,u(d-u)}{D},\qquad
  Q(k)=\frac{\sum_d c_d\,u(d-u)}{D}.$$

The sums of $b_d(d-1)$ and $c_d(d-1)$ are $D$ and zero, respectively. Both primitives start at zero. Their differences follow the signed residue rows. At a hypothetical zero $s$ with $1/2<\operatorname{Re}s<1$, the [Abel identity](SignedAbel.lean) measures one from both $P$ and $P+Q$. The contribution of $Q$ is therefore zero.

Reflection and conjugation give another zero $v=\overline{1-s}$ at the same height. Take $r=2\operatorname{Re}s-1$. Use $P+rQ$ at $s$ and $P-rQ$ at $v$. The [inner exclusion](HEIGHT-TEN.md) handles absolute height at most ten. At larger heights the [comparison](PairDemand.lean) with [modulus loss](ModulusRatio.lean) requires

$$2\log a-1/48\le |s(s+1)|V.$$

Here $V$ is any upper bound on all sufficiently late partial sums of the nonnegative charges below. Both sides in the original comparison have a factor $r$ that cancels for every positive separation, however small. The bound for a finite prefix and uniform tail passes to the limit in [the certificate theorem](AverageCertificate.lean).

## Finite charges

Use $a=10$. For $p=P(k)$ and $q=Q(k)$ charge

$$
\frac{|(a^2-k-1)p+(a^2+k+1)q|+|p-q|+(a^2+k+2-2a\sqrt{k})|q|}
     {a\,k(k+1)(k+2)}.
$$

[Power estimate](SecondRow.lean) · [Unit interval integrals](SecondRowKernel.lean) · [Directed rounding](TwoListPrice.lean)

Set $T=24576$. Up through $T$, round the square root down to $\lfloor\sqrt{10000k}\rfloor/100$, multiply the resulting charge by $10^{12}$, take the integer part and add one. Lean verifies all 48 blocks of 512 charges and the total **1,565,364,110**.

## What the periods save

For $k>T$ the charge is at most $(|P(k)|+2|Q(k)|)/(a k(k+1))$. A uniform estimate can overcharge by assuming unrelated group peaks happen together. Instead collect the labels into 21 groups per row. Each group repeats after at most 1,024 steps. For example, the group containing labels 19, 38, 57 and 76 repeats every 228 steps. Subtract a separate constant from each group so those shifts add exactly to $D$ in the base numerator and zero in the correction.

The [group witness](GroupWitness.lean) checks divisibility, the complete period of each group, the sum of shifts and the sorted lists of original signed coefficients. A group of period $d$ whose mean absolute numerator is at most $B$ costs at most $(m+d)B$ over any $m$ consecutive steps, regardless of the starting phase. The possible incomplete cycle is charged once. [Period proof](PeriodGroups.lean) · [Combining groups](GroupPlan.lean)

For $R=1024$ this gives, over any $m$ steps,

$$\sum (|P(k)|+2|Q(k)|)\le(m+R)U,\qquad
 U=\frac{99114508590+2\cdot23395952121}{10^{10}}.$$

The unused part of that allowance is nonnegative at every step. Multiplying it by the decreasing weight $1/(k(k+1))$ gives a [telescoping inequality](GroupTail.lean). The resulting complete upper bound is

$$
V=\frac{1565364110}{10^{12}}
 +\frac{U}{10}\left(\frac1{24577}+\frac{1024}{24577\cdot24578}\right)
 =\frac{9829186386253183}{6040535060000000000}.
$$

At absolute height at most 53 the normalizing product is bounded by $53^2+4$. The final comparison is

$$(53^2+4)V<229/50\le2\log10-1/48.$$

The strict margin is $16149270269796221/6040535060000000000$. Substitution of 54 fails this particular arithmetic test. Reflection covers zeros to the left of one half, excluding the trivial zeros exactly as in Mathlib.

## Replay and scope

Run `lake env python3 checks/replay_scale.py fifty-three` from the pinned research checkout. Use the README instructions in the portable kit. The coefficient search, grouping choices and external arithmetic checks are unnecessary for the proof.

This theorem does not count the zeros, prove they exist in the interval or settle all heights. It gives the ordinary critical-line conclusion for any nontrivial zero under the stated cutoff.
