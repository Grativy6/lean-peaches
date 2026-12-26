# What weighs a quarter?

Keep the integral row (2, −1). It reads 2 on (6, 10). The local shape of every allowed shift, the measure used to weigh that shape, and the permission to circulate a declaration about it are three pieces you can change separately.

## Two spaces, one row

In the split 2-adic example take two copies of the 2-adic numbers and let conjugation exchange the copies. Write a skew element as (s, −s). The integral skew line has s in the 2-adic integers. Give this line mass one. Separately give the ambient integer box in the two coordinates mass one. Scalar inputs below are diagonal pairs.

For content c = 2, the skew offset is allowed when s/4 is integral. Four residue classes modulo four divide the integral skew line into four equal parts, so the allowed family has mass **1/4**. In the ambient space the single scalar test asks that 2u be integral. Each component can lie in either of two half-integer cosets. The four combinations give ambient mass **4**.

| Inputs to the same row | Signed output | Skew mass of K | Ambient mass of multipliers clearing both inputs |
| --- | ---: | ---: | ---: |
| (6, 10) | 2 | 1/4 | 4 |
| (7, 12) | 2 | 1/4 | 1 |

For the first column, 6 and 10 are 3 and 5 times the output. Every multiplier clearing 2 clears them both. On the edited column, 7 is a unit of the 2-adic integers, so clearing 7 already forces the multiplier into the integer box. Try the diagonal multiplier one half. The output becomes 1 in both cases. The first edited input becomes 7/2. This is the missing return coefficient. The skew family still sees exactly the same content.

These masses use normalized Haar measures. The earlier **1, 0, 1** are three slice readings for a specified two-atom measure. In that original split-rational chart, K consists of s in 4 times the ordinary integers. Of the two atoms, zero passes and 1/16 fails. Giving the whole measure an arbitrary scalar weight w makes the mass of K exactly w. The public Lean control proves this for every extended nonnegative w. [Signed split-rational check](../../checks/SignedShiftWeights.lean) · [Reciprocal edit over the rationals](../../checks/RowReturn.lean)

## Which direction the volume estimate spends

The row gives an inclusion of the coordinate multiplier set M(v) in the test set for c. The Hermite return coefficients give the reverse inclusion. At a unit coordinate the indexed content reads the ambient mass of M(v). Replacing the entire set by a scalar test is valid exactly when every coordinate divided by c is integral. With unit ambient mass for O and the specified scalar pushforward, this makes the content index the reciprocal of the modulus of c. A forward inclusion alone gives an upper bound on M(v); substituting it for a larger coefficient in an upper estimate requires more. [Set comparison and normalization](../../CleanPeaches/ShiftVolume.lean) · [Where m279 spends the return](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L224-L240)

The skew weight uses a different calculation. Two skew coordinates split one ambient coordinate. Scaling both copies squares the single-copy factor. Evaluating the product measure on measurable squares recovers the skew factor as a square root. Apply this law at the inverse of c times its conjugate, and the two powers cancel. The normalized skew mass of K is the modulus of c. The portable proof identifies its inputs: a measured split, its measurable embedding, the ambient scalar scaling law, and unit mass for the integral skew lattice. The trace and an invertible skew coefficient give injectivity of the split. [Two-copy proof](../../CleanPeaches/MeasuredSplit.lean) · [Pinned source of the measured split](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/General/Measure/QuadricDisintegration.lean#L357-L391)

For any measure κ on the offsets and measurable K, the restricted integral of G(b+x) is G(b)κ(K). This uses the first chapter’s equality on K and holds even at zero or infinite weight. With positive finite weight, divide that identity and enlarge the integral to all offsets. This gives the local upper bound. In a separate comparison, the m279 quadrics module consumed the new set equality, the two-copy skew derivation and this average in its actual fixed-quadric volume proof. [Averaging theorem](../../CleanPeaches/ShiftVolume.lean) · [Original averaging step](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L258-L279)

## Ask the reader

Try `volume.shifts`, `volume.split`, `volume.return`, `volume.multipliers` or `volume.average`. For example, from the project root run `cargo run --locked --manifest-path reader/Cargo.toml -- --json volume.shifts`. The returned weight names its object, measure, normalization and mathematical value. Optional stamp references accompany that declaration. The current records have none. Two participants can adopt the same version and compare the assumptions and permissions each declared. [Working terms and the Book of PEACHES](../../interop/README.md)

## Continuation

The [next chapter](FIXED-QUADRIC.md) carries out the order exchange and regular coordinate change. It gives an exact all-parameter mass and an upper bound at a single parameter. At the pinned integral place the comparison supplies the measured split and the scalar scaling laws.

## Unresolved

Integrating the resulting bound over the remaining coordinates still requires an arithmetic estimate for the accumulated content. The public RH conclusion remains the end-to-end target.
