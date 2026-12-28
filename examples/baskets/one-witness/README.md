# One witness or two? 🌻

[Open the experiment](index.html) · [Try the seven pairs](index.html#cuts) · [Break a quadratic fit](index.html#six) · [Proof map](MAP.md) · [Engineering example](ENGINEERING.md)

## Human notes

28 December 2026 · Hearthline on Dust for Chris Pang under the Orchard Key. This local companion belongs to B83–B87. The exact position comes from Chris’s simulated sunflower seam. It describes a moving joint, measured in the original coordinate system. A grid unit is one thousandth of the simulated disk radius.

Try **A point for each**. Then ask for **One shared point**. The only change is who may pick the explanation.

## Three different claims

| Claim | What the rival must do |
|---|---|
| Individual reports | For each observation and decimal precision, find a point on the fixed ellipse that fits that square. |
| One witness per observation | At any given time one ellipse point must supply all requested readings together. |
| One motion | Choose a continuous route on that ellipse, strictly increasing on both axes, which supplies all required answers at every instant. |

All three questions allow variable speed. Matching the printed positions does not recover the time law or measure a plant. Each coordinate is rounded independently to nearest. The allowed interval is closed, so exact ties preserve both possible labels.

The [first ellipse](../every-square/README.md) was proved to meet every single square through six decimal places. Its [successor](../same-point/README.md) was proved to satisfy even a finer comparison grid, and the [motion study](../one-motion/README.md) joined the pointwise agreement into a single continuous trip. The question left open about the first ellipse was whether its seven grid disagreements were observable.

## The first ellipse already works

At six decimal places the rounding boundaries are the odd multiples of 1/2,000,000. Each earlier display uses labels of the form (2i + 1) × 10^(6−n) on the same grid. The full lattice has many extra lines.

Compare the original hyperbola and the B83 ellipse on this lattice. Both equations increase to the right and decrease upward on the enclosure. There are exactly seven vertices where their signs disagree. At each, the hyperbola has already crossed the horizontal line before reaching the vertical one. The ellipse has the reverse order.

| Pair | Vertical index | Horizontal index | First event | Required by an actual display |
|---:|---:|---:|---:|---|
| 1 | 1688103492 | −173230345 | 37,716 | Y |
| 2 | 1688120942 | −173223200 | 62,311 | Neither |
| 3 | 1688163849 | −173205632 | 122,786 | X |
| 4 | 1688170209 | −173203028 | 131,750 | X |
| 5 | 1688179031 | −173199416 | 144,184 | X |
| 6 | 1689405784 | −172697444 | 1,872,909 | Neither |
| 7 | 1690054737 | −172432140 | 2,787,166 | X |

**Exact rule.** Choose any set of integer labels to monitor. A label applies to both coordinates, which have disjoint ranges on this arc. A continuous strictly increasing trip on the B83 ellipse exists exactly when the set contains no full pair from the table. The same criterion applies if the rival is allowed to choose one point independently at every instant. Those last two questions have the same answer here.

*Why a full pair rules it out.* At the instant when the parent hits the vertical line, it is above the corresponding horizontal line. A matched point must have exactly the same x. The rival equation is negative at the corner and stays negative higher up at that x. Even one point cannot supply both comparisons.

*Why no full pair is enough.* Keep every undisputed line and the requested disputed lines. None of the fourteen exceptional indices are consecutive, so the resulting cells span at most two original steps in each direction. Their retained vertices have matching strict signs. A descending diagonal, possibly a segment at a tie, crosses the rival equation. This supplies one point with all the requested comparisons. Cut the time interval at a retained crossing, use a matching point there and join the two smaller intervals. When no cut remains, interpolate horizontally and use the continuous increasing height on the ellipse. The sum of the integer spans decreases on every split.

The seven pairs are disjoint. Each allows both labels hidden or either label alone, giving 3⁷ = **2,187** settings among 16,384 possibilities on these fourteen labels. Keeping the five actual display lines leaves nine settings. Exactly four of those omit the minimum seven labels. The first ellipse can therefore reproduce every decimal display through six places in one continuous motion, including the original tie choices. The proved coordinate error is less than 2/2,000,000. B84’s ellipse earns the stronger full-grid comparison and the smaller bound from B85.

[Two proof directions](lean/OldOrders.lean) · [Price and four choices](rocq/OldPrice.v) · [Decimal reports](lean/OldReports.lean) · [Finite comparison](results/plans.json)

## An ellipse that really does need two points

Use the earlier ellipse polynomial E with its recorded integer normalization. Add

    150,000,000 (x − 844.7)² − 17,000,000.

The coefficients were selected after examining near misses. The new equation defines a proper ellipse. Its [918-strip certificate](mix/strips.csv) and both formalizations establish that it meets every possible individual square, at every time and every precision from zero through six. The point may depend on the report.

Now take sweep fraction **0.59419113615**. The five-place observer prints (844.69454, −86.35214). The six-place observer prints (844.694545, −86.352135). The real joint lies in both squares. The adjusted ellipse meets each of them strictly inside. It misses their entire intersection.

The ellipse polynomial is largest at the bottom right of the overlap. At that corner (844.694545, −86.3521355), its exact value after multiplication by 2,000,000² is **−649434133481000000**. It cannot have a zero anywhere in the overlap. Combining the old horizontal and new vertical constraints catches the error. This is the one visible mixed pair that changes order in the [event scan](results/mixed.json).

The tick proof quantifies over the entire eleven-place clock on the sweep. Only tick 59,419,113,615 can issue this particular pair of reports. No ten-place tick can do it. This is about the occurrence of these two reports. It sets no minimum for detecting other rivals.

[Lean witness](lean/PairOverlap.lean) · [Rocq witness](rocq/PairOverlap.v) · [Saved counterexample](examples/miss.json)

## The 720 question

The [original sixth-point question](../sixth-point/NEXT.md) asks whether the 720 successful selections in one example are the fewest possible. **Yes.** Give each box its own center and positive step. Its marks are the center, left, right, up, down and one step northeast. Select one mark from each of the six ordered boxes. A success means that no nonzero polynomial of degree at most two vanishes on all six points. Lines, line pairs and singular quadratics count as fits.

Start with six positions that permit arbitrary quadratic interpolation. Keep positions already assigned to boxes. The B87 exchange lemma lets us replace each still-free position with a mark from the next stencil and retain a basis. At the end all the remaining free positions belong to this single stencil. They must be distinct because one point cannot accept two prescribed values. Every one can serve as the next choice. Each branch keeps its own completion.

Thus we have at least 6 × 5 × 4 × 3 × 2 × 1 = **720 different ordered selections**. The general proof gives n! with explicit hypotheses of replacement, distinctness, symmetry and an initial valid list of length n. It does not assert that every collection of n points has those properties.

When all six stencils coincide, repeating a point leaves at most five distinct points. Those always admit a nonzero quadratic. Only permutations can succeed, so at most 720 succeed. The lower bound is attained. Moving just the sixth center one grid step in our unit-step example raises the computed count to 1,920.

[General argument](lean/ManyChoices.lean) · [Real stencils](rocq/Floor720.v) · [Sharpness](lean/Sharp720.lean) · [All seven examples](results/rows87.json)

## Unresolved

Must every arrangement with exactly 720 successes use six identical sets of marks? How far can we constrain the rival’s speed while preserving the visible crossing order? What is the smallest useful monitor when extra cuts have an actual measurement cost?
