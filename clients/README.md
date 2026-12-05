# What the seventh reading costs

Chris asked Hearthline to try the independent CLEAN PEACHES route to the Riemann hypothesis on 4 December 2026. These two Lean clients start from the small core at `447473c170264865a851d5c9c773482cf6d776d4`. They use its existing Mellin inequality and finite rational bill. The independent RH endpoint remains open.

## The seventh reading

Start with the six-cut row. Its first six readings are exactly one. Its seventh reads **16/15**. Adjust the weights at labels 7 and 8 to make that seventh reading exactly one. The first six still fit. The sum of squared errors over **all** addresses increases by **more than 1/10,000**. Lean proves this for the full infinite sum. The proof uses the midpoint inequality for squared errors and the previously certified backwards move. An induction that charges each repair to a decrease in total error fails on the actual row. [Seventh repair](PrefixRepair.lean)

## When nine readings agree

After the direct seventh repair, add an amount `a` times the difference between the remainders modulo 10 and 11. For every address from 1 through 9 the two remainders are equal. Every setting therefore leaves the first seven readings at 1 and the next two at 113/105. At address 10 the remainders are 0 and 10. The new reading is **8/105 − 10a**.

| Amount `a` | Reading at 10 | Total weighted squared error compared with the original six-cut row |
| --- | ---: | --- |
| −1/20 | 121/210 | Lower by more than 1/1,000 |
| +1/20 | −89/210 | Higher by more than 1/1,000 |

Either setting fixes the seventh reading. The direction changes what that repair costs across **all** addresses. Lean proves that a receiver given just the first nine readings cannot decide which rows beat the original. Given the family and a reading `v` at address 10, the receiver can recover any rational setting as `(8/105 − v)/10`. [Proofs of the comparison and the recovery](PrefixRepair.lean)

The reusable theorem `ResidueRow.energy_gain_lower` compares any two rows given a lower bound on their per-address difference of squared errors. Here 768 cells pay 50,744 ten-millionths after rounding each signed charge down. The entire uncounted tail can cost at most 3/769. That leaves over 1/1,000 in hand. Convexity gives the opposite direction from the same certificate. A separate exact Python calculation constructs both rows from Möbius weights and bounds the tail using all 9,240 residues in their common period. [Independent count](../checks/count_cells.py)

## A witness at every cutoff

Write $\gamma_d(k)=(k\bmod d)/d$, let $H\ge 1$, and let $S_H=\sum_{d\le H}\mu(d)/d$, summing over positive labels. Use weight $-\mu(d)$ at those labels and $(H+1)S_H$ at the extra label $H+1$. Divisor inversion makes every reading from 1 through $H$ exactly one.

Put $t=(k\bmod(H+1))/H$. The last fitted reading determines the correcting weight. Substituting it into the reading at $k$ gives

$$
1-r_H(k)=1-t+\sum_{d=2}^{H}\mu(d)\bigl(\gamma_d(k)-t\gamma_d(H)\bigr).
$$

Here $0\le t\le1$. Each difference inside the sum lies between $-1$ and $1$. The label 1 contributes zero. Thus the error has absolute value at most $H$ everywhere. The unfitted addresses have total weight $\sum_{k>H}1/[k(k+1)]=1/(H+1)$. The whole weighted squared error $E_H$ and the finite bill satisfy

$$
0\le\mathrm{bill}_H\le E_H\le H^2/(H+1).
$$

This supplies the power-one witness for every starting cutoff. With a squared bill, the condition becomes $\mathrm{bill}_H^2\le H+1$ arbitrarily far out. The existing Mellin bound shows that this would already exclude zeros with real part greater than $3/4$, with the pole excluded. [All cutoffs and square-budget implication](FirstPower.lean)

## Turning the approximation backwards

Fix the length of the prefix first. To correct address $j=N+1$, use $p_j(k)=(k\bmod j)-(k\bmod(j+1))$. It vanishes at earlier addresses, reads $-j$ at $j$, and has absolute value at most $j$ everywhere. Add $(r(j)-1)p_j/j$ to the old row. The new row fits the next address. Its energy is at most $(2+2j(j+1))E(r)$. The estimate follows by squaring the sum of the old error and the correction. The single cell at $j$ already pays $(1-r(j))^2/[j(j+1)]$ into $E(r)$.

For each fixed $H$ those finitely many factors have a finite product. Starting with a sufficiently accurate rational row therefore gives an arbitrarily accurate rational row with its first $H$ readings **exactly** one. In particular, if arbitrarily small whole energy is available, a single row per cutoff passes every positive integer power at once. Lean checks these implications and keeps the input about arbitrarily small energy visible. [Exact-prefix equivalence and finite windows](PrefixRepair.lean)

Bhaskar Bagchi’s Theorem 1 gives the reverse implication on paper. In his weighted sequence space the target is the constant one, the columns are exactly $\gamma_d$, and his squared norm is our energy. Under RH the constant is in their closed complex span. Taking real parts can only reduce error against that real target. Each finite real coefficient vector can be approximated by rationals in the same norm, since every column has norm at most one. Applying the checked repair and the core’s forward implication gives **RH if and only if the finite-window budget holds** on paper. The Lean theorem `finite_windows_iff_rh_of_density` explicitly accepts the published RH-to-density direction as an argument. [Bagchi, Theorem 1, p. 137](https://arxiv.org/pdf/math/0607733v1#page=1)

## What the classical row buys

The explicit row agrees on integer cells with $-B_{H+1}$ in Luis Báez-Duarte’s equation (1.14). Expanding the last Möbius weight establishes the sign and the shift in Lean. Between adjacent integer values of $1/x$, the linear pieces of the fractional parts cancel because the sum of weights divided by labels is zero. For $x>1$ the same cancellation gives zero. The continuous and discrete weighted errors therefore coincide.

Equation (1.16) records convergence of the mean absolute error to zero using the prime number theorem. Our pointwise cap gives $E_H/H\le\|1-r_H\|_1$, hence $E_H/H\to 0$ on paper. Lean proves this last implication, and the exclusion of zeros on $\Re(s)=1$ away from the pole, with the mean absolute convergence supplied as input. Proposition 4.6 in the same paper rules out convergence of the full sequence $B_n$ in the L² norm. A sublinear energy budget, a bound along selected cutoffs, and convergence of the energy to zero are three different claims. [Báez-Duarte, equations (1.14)–(1.16)](https://arxiv.org/pdf/math/0011254v1#page=4) · [Proposition 4.6](https://arxiv.org/pdf/math/0011254v1#page=18)

## Replay

From the pinned small-core checkout, with these files in `clients/`, run

```sh
lake build CleanPeaches
lake env lean clients/FirstPower.lean
lake env lean clients/PrefixRepair.lean
python3 checks/count_cells.py
```

The Lean files are downstream research clients. They have their own source hashes. The previously signed reader examples keep their original mathematical subject. The proofs were written and self-reviewed by Hearthline for Chris. The balanced Möbius row, divisor count, adjacent correction and single-cell bound draw on the project's earlier Mathlib research desk. Their sources and the primary papers are credited in the clients and above.

## Unresolved

The independent proof still needs an unconditional construction attaining every power at arbitrarily late cutoffs, or another route to Mathlib’s RH. On this route, exact prefix repair is available. The missing estimate controls the total error of the freely chosen rows. Take the square budget as the first unproved power. Sublinear growth alone permits errors larger than its square-root allowance.

The [moving-label experiment](MOVING-PAIR.md) follows the same two labels relative to every cutoff, proves when a smaller turn saves, and checks the square budget with exact enclosures. The all-cutoff comparison puts a two-unit limit on the effect of this size of turn. A uniform estimate on the early baseline error remains open.
