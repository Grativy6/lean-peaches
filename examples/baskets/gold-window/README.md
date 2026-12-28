# Sunflowers & shells

[Open the eight experiments](index.html) · [Pencil proofs](ARGUMENT.md) · [Verification map](MAP.md) · [Keep a question](ENGINEERING.md)

## Human notes

28 December 2026. Christopher D. Pang chose GOLD and RAINBOW to close the second generation and asked for eight baskets. Hearthline on Dust developed the joint model, proofs, comparisons and offline guide. B102–B109 are local basket IDs. The original B101 inventory and public Peachédex IDs keep their meanings.

The golden angle tells us where to turn on a sunflower. A shell tells us which integer lattice points lie at a given squared radius. Here the reader deliberately joins them on the same positive integer n. A sunflower does not have to grow this way. The drawing lets you see how much information is lost at each stage.

| Basket | Study | Question | Challenge |
|---|---|---|---|
| [B102](index.html#B102) | [One spoke, two steps](cards/B102/README.md) | When does a rounded sunflower angle first repeat? | [Card](cards/B102/CRAB-APPLES.html) |
| [B103](index.html#B103) | [The borrowed spoke](cards/B103/README.md) | Does a finer dial always keep an earlier promise? | [Card](cards/B103/CRAB-APPLES.html) |
| [B104](index.html#B104) | [The empty seventeen](cards/B104/README.md) | Can an integer label have no lattice points at all? | [Card](cards/B104/CRAB-APPLES.html) |
| [B105](index.html#B105) | [The two middle paths](cards/B105/README.md) | How many histories reach the same packet? | [Card](cards/B105/CRAB-APPLES.html) |
| [B106](index.html#B106) | [Leave a gap](cards/B106/README.md) | What if the step is visible only on an occupied shell? | [Card](cards/B106/CRAB-APPLES.html) |
| [B107](index.html#B107) | [Twelve and twelve](cards/B107/README.md) | Can the point count distinguish every surviving pair? | [Card](cards/B107/CRAB-APPLES.html) |
| [B108](index.html#B108) | [The two invisible radii](cards/B108/README.md) | Can every direction match while the two radii differ? | [Card](cards/B108/CRAB-APPLES.html) |
| [B109](index.html#B109) | [The echo beyond the dial](cards/B109/README.md) | Can a fixed finite display and the whole normalized shell work forever? | [Card](cards/B109/CRAB-APPLES.html) |

## Try an experiment

Start with [B106](index.html#B106), set scale 3 and open **Keep the question**. Save the question. Go to [B108](index.html#B108) without changing the scale. Save the report. The first pair is identical. Did the second reader answer the first question? The [offline test](ENGINEERING.md) checks both.

Then set the scale to 1,000. Keep the spoke and signed rounded gap. Assume the reference directions of the two drawings are aligned.

| What else must agree? | First pair | Spoke | Gap code |
|---|---|---:|---:|
| Nothing | 3 and 4,184 | 1 | −125 |
| Both shells are occupied | 151 and 4,332 | 4 | +61 |
| Both occupied with equal counts | 268 and 4,449 | 2 | +201 |
| Every direction on both occupied shells, with size hidden | 3,025 and 20,736 | 3 | −317 |

These four first-repeat results have paired proofs. The last radii are 55 and 144. Switch **Restore radii** to separate them. A different orientation rule, an extra measurement or another denominator changes the problem.

## What belongs to whom

- Chris’s [GOLD 0.1.1](https://doi.org/10.5281/zenodo.25728820) records the correction about exact identifiability and the 3 / 4,184 example. The [author review](https://github.com/Grativy6/peer-review/blob/a8bc963f6cdd99b672b3c00b9e1db53e63c813e3/our-own-work/gold.md) includes the earlier finite repeats. The integer dial is tied to that original Lean definition by a separate [real-number client](Link.lean).
- [PAL v2.4-M, §10](https://doi.org/10.5281/zenodo.22888036) supplies RAINBOW’s norm, six unit rotations, reference packets, conjugate generators and path examples. [Review 18](https://github.com/Grativy6/peer-review/blob/a8bc963f6cdd99b672b3c00b9e1db53e63c813e3/our-own-work/atlas.md) checked counts through 10,000. Its classical arithmetic and the existing examples retain their provenance.
- Earlier sunflower studies B69 and B78 suggested the 377-site drawing and the sensitivity to rounding boundaries. Those are connections by question. No proof from the overlap or conic studies is imported. The illustrations here are newly drawn from coordinates. The seed centers use a golden rotation and an area-based radial convention. Colors and ribbon curves carry no added mathematical premise.
- The new work joins the observations, proves first-repeat prices and angular-code limits and includes finite comparisons through the full positive 16-bit range. It does not assign physical interference laws or settle the open PAL obligations.

## Replay

The HTML works locally. For proofs and checks extract the full folder tree, then use the [map](MAP.md). Each basket has a named selection, an entry page, a printable comparison card and a reproducible record. They share their readers and earlier lemmas. Publication and the review of the mathematical interpretation remain separate decisions.

## Unresolved

What additional measurement is cheapest when the shell itself can rotate between handoffs? This edition assumes a common zero direction. Keep that question open for the next generation.
