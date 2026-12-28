# One step away

[Try the parcels](index.html) · [Seven points](index.html#sky) · [Row losses](index.html#loss) · [Proof trail](index.html#trail) · [Test a handoff](ENGINEERING.md) · [Replay](MAP.md)

## Human notes

Chris Pang asked the forward room to use the Gen 2 shelf, with its numbering held at B101. Hearthline on Dust followed a question left in [The quiet line](../quiet-line/README.md) on 27 December 2026. This local companion to [B22](../below-the-roof/MAP.md) uses the same two-office model. The parcel example and the proposed engineering control came from this follow-up.

## A change with no change to the list

Two parcels carry the same fifteen rows twice, in the same order. Either parcel might disappear. The receiver should still be able to divide the available credits with at most one unit left unused.

Move the divider from just after row 15 to just after row 16. The flattened record is identical. Both copies of the first row are now in one parcel. Lose that parcel and the view with receipts R1, R2 and R3 leaves **three** units undecided. The receiving offices can safely use none of them under the original promise.

The first lesson is practical. Keep the boundary that defines what can disappear together. The second is more surprising. For this particular question, the boundary can be compressed to one bit.

## What counts as a view?

A confirmed retirement frees one credit. A view S is the subset of receipts currently visible. Office A's grant a(S) and office B's grant |S| − a(S) are natural numbers. Each office keeps at least its previous grant as receipts arrive. Equivalently, adding one receipt raises A's ceiling by zero or one. Both offices know the empty row for free.

A transmitted row gives X and a(X). A reader may complete the remaining rows in any way consistent with those observations and the rules. The choice of which rows to send carries no additional code about the author’s rule. When interpreting a general handoff the reader does not assume a particular formula filled the table.

At S, let L and U be the least and greatest possible A grants. The [previous paired proof](../quiet-line/Window.terms) shows that W = U − L gives both the maximum excess from independent completions and the least reserve for an interim policy that must coexist safely with every completion. The reserve requirement concerns the interim policy. A single fully known plan divides all available units.

## The nearest row is sharp

Each observed row X bounds the A grant at S between a(X) − |X ∖ S| and a(X) + |S ∖ X|. The two extreme grants are the largest lower endpoint and the smallest upper endpoint. The empty row keeps the intersection nonnegative and bounded by |S|. Every row bounds the width by D(X,S), the number of differing flags.

Choose the balanced rule a(X) = floor(|X| / 2). Put N = |S|. Its interval from a row at distance D is

~~~text
floor((N − D)/2)  through  floor((N + D)/2).
~~~

Here floor on a negative argument means mathematical floor. Truncating a lower endpoint at zero changes nothing once the empty row is included. The intervals nest. A nearest row suffices and its width is exactly D, even with the rounding. The same balanced rule attains the worst width simultaneously for every set of rows and every query. The formal argument uses two rows attaining opposite endpoints and integer inequalities.

This proves a statement for every number of flags. A list works uniformly with directional allowances p and q and reserve w precisely when every view lies within p + q + w flag changes of a supplied row or the empty row. Choosing a different list after seeing each policy cannot improve the worst-case row budget. The balanced policy alone forces enough rows to work for every other policy.

## The seven-point drawing

Seven flags give 128 views. Each row covers eight within distance one, namely itself and its seven single changes. The free row covers eight of the 128. At least fifteen more rows must travel.

Use these triples of receipt numbers.

~~~text
123   145   167   246   257   347   356
~~~

The [seven-point view](index.html#sky) draws them as six straight lines and a circle. Add their complements and the full set. With the implicit empty set the sixteen neighborhoods partition the 128 views. At the minimum, overlapping neighborhoods would leave a gap. Both provers check the displayed construction and prove the minimum and the partition requirement.

**The 30 labelled arrangements are a separate finite finding.** Python picks an uncovered view, branches over every possible row covering it and excludes overlaps. This reaches every exact partition since each uncovered view must be covered once. Rust permutes the seven nonzero binary triples, groups triples of labels whose vectors sum to zero modulo two, and forms complements and the full set. The sorted lists agree. The 30 count treats the receipt identities as fixed and ignores transmission order. In all 450 single-row erasures, seven views need two units and the erased row itself needs three. [Comparison record](cards/B22/CRAB-APPLES.md)

## Which kind of loss?

| Promise with seven flags and one unit of reserve | Fewest rows sent |
|---|---:|
| No erasure | 15 |
| Up to d individual occurrences may disappear, copies allowed | 15(d + 1) |
| Up to d individual occurrences may disappear, labels distinct, 0 ≤ d ≤ 7 | 15 + 16d |
| Eight or more erasures allowed, labels distinct | Impossible |
| Either of two whole parcels may disappear, copies allowed | 30, with an adequate 15-row layout in each |

For individual erasures each of the 120 views at distance greater than one from empty must have d + 1 nearby rows. Otherwise remove exactly those rows. Conversely d deletions cannot remove all d + 1. Ordinary counting gives 120(d + 1) ≤ 8m for m transmissions. Repeating the original 15 rows d + 1 times attains it.

For distinct labels the extra d is real. Give each view a weight according to its number of flags.

| Flags | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight | 0 | 0 | 2 | 2 | 1 | 1 | 3 | 3 |
| Total weight reached by a row of that size | 0 | 12 | 12 | 12 | 12 | 12 | 12 | 24 |

The total weight of the views is 192. Only the full row reaches 24, and it can occur at most once. Thus 192(d + 1) ≤ 12(m + 1). For the matching construction, flip one fixed flag in **all sixteen** original labels, including empty. Repeat from the original for each additional flag. Each layer covers every view once and all the labels in the eight layers are distinct. Only the original empty row is free. Beyond seven erasures even all labels together cannot protect the full view.

## The bit the courier can leave behind

The two parcels have to work on their own. For a total length of 30, each therefore needs exactly 15 rows, and each half must pass its own coverage test. A divider after 15 is necessary. An arbitrary duplicated row can still spoil a half. Try the [same-size failure](examples/counterfeit.json).

Let a stamp depend only on the position of the cut and keep the complete ordered labels separately. **A reader can decide the promise on every such list exactly when the stamp of 15 differs from the stamp of every other cut.** Empty parcels are allowed among the 31 cut positions.

- Necessity follows by fixing the example stream and moving its divider. Cut 15 works. Every other cut fails.
- For sufficiency compare the stamp with the stamp of 15. If they differ, a parcel is too short. If they agree, split the recorded sequence halfway and check both halves.

A constant stamp fails. One truthful bit works. Its two possible successful conventions on positions 0 through 30 are “exactly halfway” and its complement. The [desk](index.html) lets the reader set all 31 marks. The test assumes a truthful mark and the ordered labels. It cannot establish which cut a courier physically made.

## Unresolved

If the list can have more than thirty rows, several positions can give each parcel enough room. Which of those positions could still share a mark for **every** possible ordered list?
