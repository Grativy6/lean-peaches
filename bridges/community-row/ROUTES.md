# Two paths of 23 steps

[Start with the row](README.md) · [What was checked](MAP.md) · [Hidden uses](HIDDEN.md)

Read each column **down**. Each step takes one reference in a stored declaration body. The arrows run from a result to something it uses. Read upward to see what relies on a lemma. Row numbers count hops from the respective root. They do not measure proof difficulty.

The two columns have the same length and 13 matching declaration names at the same positions. A shared name is a place to compare the sources. It cannot certify equal types or proofs across revisions. There is no proof arrow across a row of this table.

| Step | Lean PEACHES · ordinary RH | Readable community edition · RH |
| ---: | --- | --- |
| 0 | [`riemannHypothesis`](../../CleanPeaches/PrimeEndpoint.lean) | [`riemannHypothesis`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean#L9) |
| 1 | [`primeClassBound`](../../CleanPeaches/PrimeEndpoint.lean) | [`grh`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/OneSidedBound.lean#L174) |
| 2 | [`eventually_primeRemainder_le_mul_rpow`](../../New/Reduction/OneSidedBound.lean) | [`eventually_primeRemainder_le_mul_rpow`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/OneSidedBound.lean#L137) |
| 3 | [`eventually_primeRemainder_natCast_le`](../../New/Reduction/OneSidedBound.lean) | [`eventually_primeRemainder_natCast_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/OneSidedBound.lean#L78) |
| 4 | [`primeRemainder_le`](../../New/Reduction/OneSidedBound.lean) | [`primeRemainder_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/OneSidedBound.lean#L52) |
| 5 | [`star_inequality`](../../New/Reduction/MainInequality.lean) | [`star_inequality`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/MainInequality.lean#L136) |
| 6 | [`enough_forms`](../../New/Reduction/ShortAndEnough.lean) | [`enough_forms`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/ShortAndEnough.lean#L366) |
| 7 | [`targetDim_pos`](../../New/Reduction/ShortAndEnough.lean) | [`exists_le_finrank_iSup_range_normalizedPoincare`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Reduction/ShortAndEnough.lean#L343) |
| 8 | [`finrank_targetForms_ne_zero`](../../New/Spanning/SecondMoment/SpanningTheorem.lean) | [`isSpread_goodPoincare`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L338) |
| 9 | [`isNearIsometry_e₀_comp_scaledPoincare`](../../New/Spanning/SecondMoment/SpanningTheorem.lean) | [`isNearIsometry_e₀_comp_scaledPoincare`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L260) |
| 10 | [`isNearIsometry_piTensorElem_comp`](../../New/Spanning/Unfolding/Moments.lean) | [`isNearIsometry_piTensorElem_comp`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Unfolding/Moments.lean#L1244) |
| 11 | [`hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`](../../New/Spanning/Unfolding/Moments.lean) | [`hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Unfolding/Moments.lean#L1201) |
| 12 | [`hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`](../../New/Spanning/Unfolding/Moments.lean) | [`hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Unfolding/Moments.lean#L1124) |
| 13 | [`re_sum_coeff_mul_trace_besselTranslate_le`](../../New/Spanning/Unfolding/Moments.lean) | [`re_sum_coeff_mul_trace_besselTranslate_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Unfolding/Moments.lean#L1050) |
| 14 | [`sum_norm_reducedCharMean_sq_le`](../../New/Spanning/Unfolding/Moments.lean) | [`sum_norm_reducedCharMean_sq_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Unfolding/Moments.lean#L1008) |
| 15 | [`isHaarMeasure_groupMeasure`](../../New/Spanning/Frames/StandardLevel.lean) | [`isHaarMeasure_groupMeasure`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Frames/StandardLevel.lean#L1056) |
| 16 | [`groupMeasure_boxSet_le`](../../New/Spanning/Frames/StandardLevel.lean) | [`groupMeasure_boxSet_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Frames/StandardLevel.lean#L987) |
| 17 | [`exists_kernel_isDisintegration_coordinateBox_le`](../../New/Spanning/Frames/StandardLevel.lean) | [`floorMassLe_idealZeta`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Frames/StandardLevel.lean#L958) |
| 18 | [`exists_kernel_isDisintegration_le`](../../Lib/SiegelWeil/OneVector/StandardQuadrics.lean) | [`exists_kernel_isDisintegration_coordinateBox_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/New/Spanning/Frames/StandardLevel.lean#L600) |
| 19 | [`quadricMeasure_coordinateBox_le`](../../Lib/SiegelWeil/OneVector/StandardQuadrics.lean) | [`exists_kernel_isDisintegration_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L467) |
| 20 | [`chartMeasure_coordinateBox_le_dimension`](../../Lib/SiegelWeil/OneVector/StandardQuadrics.lean) | [`quadricMeasure_coordinateBox_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L313) |
| 21 | [`chartBox_le_idealSeries`](../../CleanPeaches/OuterChart.lean) | [`lintegral_quadricFibre_coordinateBox_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L224) |
| 22 | [`unitBox_content_le`](../../CleanPeaches/UnitBox.lean) | [`lintegral_boxQuadricFibre_add_eq`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L201) |
| 23 | [`row_implication`](../../CleanPeaches/Row.lean) | [`flatChart_hyperbolicGram_add_shift_mem_coordinateBox_iff`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L136) |

**Three turns to notice**

* Step 1 takes the PEACHES prime-class route on the left and the community GRH route on the right.
* Step 5 uses the main inequality on each side. Compare the source versions before moving between them.
* Step 23 reaches two different destinations. The left ends at the forward row theorem. The right ends at the original box equivalence. Only the separate test in [check.py](check.py) inserts an actual call between the two developments.

[Saved left path](../../checks/ordinary-rh.paths.json) · [Saved right path](upstream-path.json) · [Bridge receipt](result.txt)

Regenerate with `python3 routes.py --write`. Running without a flag checks for drift.
