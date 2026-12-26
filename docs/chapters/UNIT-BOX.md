# How an ideal pays for the box

Take a pair of integers modulo four. Count how many choices of \(a=0,1,2,3\) turn **both** entries into zero when you multiply by \(a\). With \((2,-2)\), the choices are 0 and 2. With \((0,0)\), all four work.

Try all sixteen pairs. Twelve pairs admit one multiplier, three admit two, and one admits four. Their total is \(12+6+4=22\). Counting by divisibility gives a short upper bound. Each row of the table includes the more divisible pairs below it.

| What the two entries share | Number of pairs in the box | Allowance per pair | Total allowance |
| --- | ---: | ---: | ---: |
| Divisibility by 1 | 16 | 1 | 16 |
| Divisibility by 2 | 4 | 2 | 8 |
| Divisibility by 4 | 1 | 4 | 4 |

The allowance is 28. The count is 22. You can point at the six extra units on the board. The pair \((0,0)\) appears in all three rows and receives seven units of allowance for four multipliers. Each of the three pairs with weight two receives three units. Dividing by sixteen gives an average of \(11/8\) and a budget of \(7/4\). [Exhaustive Lean calculation](../../checks/IdealBudgetCheck.lean)

You can change the inputs in the Rust reader. Its `--multipliers` command accepts a positive modulus and any number of signed decimal integers. The integers use arbitrary precision. For example,

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --multipliers 12 -6 9

returns a count of 3 and a stride of 4. The admitted representatives are \(0,4,8\). The count is the gcd of the modulus and the absolute values of the entries. Multiplying the stride by \(j=0,\ldots,g-1\) lists every solution exactly once. The Lean theorem constructs that bijection. Empty input after the modulus leaves every multiplier available. Adding a single zero gives the same count while preserving that extra coordinate in the exchanged result. [General proof](../../CleanPeaches/ResidueMultipliers.lean) · [Rust calculation](../../reader/src/multipliers.rs)

## Carry the same counting question to the measured box

The integer ring now has ambient measure one. For an integral point in the box, collect the \(k\) specified entries into a vector \(v\). The signed row reads a unit \(c\) from them. Its integral coefficients make \(c\) integral. Its return coefficients put every selected entry in the principal ideal \(cO\). The index law for the place gives this ideal a finite index \(N=1/m(c)\). The content reading at the chosen regular entry also equals \(N\).

On the part charged to this ideal, each selected coordinate lies in a set of measure \(1/N\). The \(k\) coordinates have product measure, so the box costs \(N^{-k}\). The reading weighs \(N\). That pays \(N^{1-k}\) for this ideal. Summing the allowances over the finite-index ideals gives

\[
 \text{unit-box content integral}\ \leq\
 \sum_{I} [O:I]^{-(k-1)}.
\]

The proof first restricts each covering box to the part with the specified reading and ideal volume. When the displayed sum is finite its positive terms give a countable cover. When it is infinite the inequality remains true and supplies no finite estimate. The number two in the source theorem plays no part in this deduction. A separately established upper bound of two on the ideal series still gives a useful numerical consequence. [Unit-box proof and its exact place assumptions](../../CleanPeaches/UnitBox.lean)

## Two places where a reading can fail

In the full chart both \(t\) and the *chosen* entry of the paired tail must be units almost everywhere. The product measure transfers the scalar unit law to that entry. Now the signed-row inequality on regular inputs can be integrated across the other coordinates. A law concentrated on a vector with entries \((1,0)\) illustrates what would go wrong if we checked the wrong coordinate. The first entry is a unit with probability one. The second fails with probability one. [Outer-coordinate argument](../../CleanPeaches/OuterChart.lean) · [Atom control](../../checks/IdealBudgetCheck.lean)

The finite residue exercise counts annihilating multipliers. On the measured chart a selected nonunit has an infinite indexed reading by definition. Its exceptional set is addressed by the measure hypotheses. The two calculations share the divisibility budget. They have different domains and different rules at that boundary.

For \(k\) paired coordinates, \(h\) middle coordinates and a unit box scale \(u\), the chart mass is at most the ideal series at \(k-1\) times \((1/m(u))^{2k+h+1}\). The ideal factor pays for the unit box. The exponent comes from [scaling the box and its weight](CONTENT-SCALE.md). An arbitrary middle matrix is enough for this pushforward bound. To identify the point with a particular form level, use its [label test](FIXED-QUADRIC.md).

## Why this joint is on the RH route

In the recorded reference derivation the prime-error estimate uses a dimension estimate for forms. That estimate uses the near-isometry argument, which reaches a bound for a lattice measure and then this coordinate-box theorem. The search found a 19-edge path from the reference `riemannHypothesis` down to the box theorem by following constants in actual proof bodies. Each of the nine source modules on the two recorded paths matches m279 byte for byte. The record identifies the exact comparison checkout. [Declaration-by-declaration paths](../../comparisons/m279/reference-paths.json) · [Lean path reader](../../comparisons/m279/ReferencePath.lean)

The portable chapter builds directly from stock Mathlib. For the optional comparison, apply only [the whole-box patch](../../comparisons/m279/whole-box-caller.patch) to a clean m279 worktree and check `StandardQuadrics.lean` using the replay instructions in the [fixed-quadric chapter](FIXED-QUADRIC.md). The replacement plugs the measured place’s actual inputs into the portable theorem and retains the original public statement for its callers. The [community source](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L291-L357) and the [related Tau Ceti ideal-series comparison](https://github.com/TauCetiProject/TauCeti/blob/1fb0789b2d6f20cffded6f99a9f4739c45dbb791/TauCeti/LinearAlgebra/Submodule/Zeta.lean) record the mathematical ancestry.
