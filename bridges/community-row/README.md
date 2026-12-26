# One signed row, two proof paths

[Compare the 23 steps](ROUTES.md) · [Run the check](MAP.md) · [Seven hidden uses](HIDDEN.md) · [Back to the orchard](../../README.md)

To [try the numbers](index.html), open `bridges/community-row/index.html` in a local checkout or an extracted [repository download](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip). It runs offline.

**If a reading divides into whole bundles, must the parts do so too?**

Take three times the first number and subtract the second. Read these two pairs.

| Inputs | Reading | Divide each input by 9 | Both whole? |
| --- | ---: | --- | --- |
| 10 and 21 | 9 | 10/9 and 7/3 | No |
| 9 and 18 | 9 | 1 and 2 | Yes |

Both readings give one whole bundle. Only one pair passes the coordinate test. That is the danger in running the implication backward.

## Follow the row into the proof

1. **Combine.** For an integral row of coefficients and a vector of values, scale every value by the same multiplier. If those scaled coordinates are integral, their row sum is integral by closure under multiplication and addition. This is [`row_implication`](../../CleanPeaches/Row.lean#L38-L43).
2. **Move.** [`scaled_shift_mem`](../../CleanPeaches/QuadricShift.lean#L108-L112) uses that one-way result. The unchanged paired coordinates pay for a displacement in the first block. Once the displacement is integral, adding it and subtracting it both preserve integrality. **Moving the point back does not require reversing the row implication.**
3. **Measure.** Equating two sets of allowed multipliers asks for the reverse implication too. When the reading `c` is an ambient unit, test the reciprocal `c⁻¹` on every coordinate. See [the return test](../../CleanPeaches/Row.lean#L45-L64), [its finite-place application](../../CleanPeaches/Layer/FinitePlace.lean#L27-L36) and [the volume comparison](../../docs/chapters/SHIFT-VOLUME.md).

## Where the two versions meet

| Look for | Lean PEACHES | Readable community edition |
| --- | --- | --- |
| The row argument | [The finite sum](../../CleanPeaches/Row.lean#L38-L43) | [Original box proof](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L136-L188) |
| Using both directions of box membership | [First fibre](../../docs/chapters/FIRST-FIBRE.md) | [Indicator functions in the integral](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L201-L217) |
| Where the content equivalence remains | [A test for every multiplier](../../CleanPeaches/Layer/FinitePlace.lean#L27-L36) | [The equation of sets at `Set.ext hc`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L245-L264) |
| Where the argument leads | [Ordinary RH reconstruction](../../docs/rh/THE-RH-ROUTE.md) | [Public conclusions](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean) |

In [#11880](https://github.com/leanprover-community/riemann-hypothesis/pull/11880) the paired coordinates were brought together so that both directions of box membership could use them. The current community proof obtains integrality of the row value from a stronger hypothesis about *all* multipliers. The [bridge test](check.py) drops that hypothesis from two private translation lemmas in a temporary copy, then calls the actual PEACHES theorem. The later measurement still uses the full equivalence.

Lean accepted the changed module and [the checker followed the new reference](result.txt). **The call exists in the test copy.** The original community source has no dependency on this repository. The [two recorded paths](ROUTES.md) have equal length, different routes and different destinations. This check concerns one substitution. It does not identify the two developments as equivalent or supply an independent proof of RH.

[Try the opposite mistake](HIDDEN.md) · [Return to the Peachédex](../../peachedex/README.md)
