# The first fibre integral

**What do you want back?** If you measured one slice of the box, you can reuse its mass after an allowed move. You have to ask for the matching slice. On the original signed row below, keeping the old address gives **0** and following the row gives **1**.

## Change the quadric and watch the address

Use pairs of rational numbers. Add and multiply componentwise, exchange the components to conjugate, and call a pair integral when both components are integers. Read (6, 10) with the signed row (2, −1). Its output is 2. In this chart scalar integers occupy both components, so the content is (2, 2).

Start with the two outer coordinates at zero. Move the quadric by (4, −4). Dividing this offset by the content times its conjugate gives (1, −1), an integral pair. The displacement computed from the signed row changes the two outer coordinates by **(0, 4)** and **(0, −2)**.

| Which slice do we read? | First chart coordinate at the zero atom | Does that atom pass? | Mass of the slice |
| --- | --- | --- | ---: |
| Original quadric, original address | (0, 0) | Yes | **1** |
| Moved quadric, original address | (1/2, 0) | No | **0** |
| Moved quadric, matching address | (0, 0) | Yes | **1** |

Here is the whole measurement. Give the zero atom weight 1 and the skew atom (1/16, −1/16) weight 2. Use the trace-one element (1, 0), the skew coefficient (1, −1), chart coordinate t = (8, 8) and box scale u = 1. At the old address the chart’s first coordinate on the atom (s, −s) is (8s, −8s). Moving the quadric alone makes it (1/2 + 8s, −8s). On the second atom the second component is −1/2 either way, so its two units of weight are rejected. At the matching address the row theorem pairs both original readings at the same atoms. Lean proves the three entries in the last column for this very measure. [Exact example](../../checks/SignedShiftWeights.lean)

## Where the proof spends the row

1. **Point.** The fixed paired coordinates supply integral scaled inputs. Their signed row gives an integral scaled content. For an allowed offset, the chart calculation then gives integral scaled displacements. Adding or subtracting those displacements preserves box membership. The pairing identity also keeps the chart’s first coordinate fixed as the quadric moves. Thus every old indicator agrees with its matched indicator at the same fibre coordinate a. [Chart and signed displacement](../../CleanPeaches/QuadricShift.lean)
2. **Slice.** Integrate the matched indicators in a against any shared inner measure. This gives $F_b(w)=F_{b+x}(w+e)$. The row fixes e before either integration variable is chosen. A measured old value now transfers to one specific new address. [Inner equality](../../CleanPeaches/FibreIntegral.lean)
3. **Total.** Integrate the slices in w. Measurable addition and a right-translation-invariant outer measure let the outer integral absorb e. The result is $G(b)=G(b+x)$ for every offset x in the proved subgroup K. [Outer caller](../../CleanPeaches/FibreIntegral.lean)

Two small controls let you pull the steps apart. On two equally weighted points, the left singleton and the right singleton both have mass 1 although their readings at zero differ. With weights 1 and 2, translation still pairs the points but their unshifted singleton masses are 1 and 2. [Both counterexamples in Lean](../../checks/FirstFibreCheck.lean)

The next chapter weighs K and identifies the return witness. [Shift volume](SHIFT-VOLUME.md) · [Build and lookup](../../README.md)
