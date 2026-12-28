# Why 96 and two?

[Experiment](index.html) · [Proof map](MAP.md) · [Ledger](examples/teams.csv)

## Start with the readings

Write **U** for the set of x labels in the pool. The earlier [52-set classification](lean/FiftyTwo.lean) says that U wins exactly when U contains a winning set of five x labels. Each such set works with all four y labels even after one erasure. A losing pool fits at least one of 31 rival ellipses when Y4 goes missing. The classification covers all 2,048 x pools on this clock.

The earlier [minimum theorem](lean/EveryVoice.lean) gives k + 4 distinct x labels for k indispensable observers when 2 ≤ k ≤ 5. At that minimum the team has a shared core **C** of four x labels. Each observer adds one different petal. Write **P** for the petals, the k labels of U outside C. Each row is C together with exactly one member of P.

## Which labels can be petals?

A full pool needs a winning five. If any winning five omits petal p, the team still wins when the person bringing p leaves. Conversely, if every winning five uses every petal, removing any person destroys all the winning fives. Removing still more people cannot restore a missing witness.

Intersect every winning five inside U. Call that intersection I, provided at least one such five exists. **Every k-element subset of I gives exactly one team.** Its complement in U is the core. Equivalently, for every winning five W inside U the union of C and W must be U. This is the test in [Candidates](lean/Candidates.lean).

| Team size | Size of U | Required size of I | Such pools | Teams each | Subtotal |
|---|---:|---:|---:|---:|---:|
| Four | 8 | 5 | 16 | 5 | 80 |
| Four | 8 | 4 | 16 | 1 | 16 |
| Five | 9 | 5 | 2 | 1 | 2 |

An intersection of size five means exactly one winning five is present. A quartet can leave any one of those five in the shared core. With two or more distinct winners their intersection has at most four labels. If four remain, the quartet must use them all. A quintet needs all five, so a second winning five always disqualifies its pool.

For example, pool 447 contains X1–X6, X8 and X9. Its only winner is X1, X3, X5, X8 and X9. Everyone needs X2, X4 and X6 in their shared core. Whichever of the five winning labels joins those three picks out one of the five possible cores.

## Why the list settles the question

Both provers compute the scan on the eleven-label universe. They compare it with the explicit roster, check every team's full and reduced pools, and verify duplicate freedom. The separately proved completeness argument takes an arbitrary minimum team, extracts its core and proves its code passes the scan. The listed rows contain its rows and have the same size. Distinctness forces equality of the two sets.

Two codes for the same team have the same union. Any pair of different observers recovers their shared core by intersection. Thus they also have the same core, so both codes coincide. This is why a change of seating order cannot create a new team.

## The two fifth observers

Encode Xi by the bit of value 2^(i−1). In both quintets, C has code 106. The common four rows are 107, 110, 122 and 362. The fifth is 234 or 618. The two pools have codes 511 and 895 and winning sets 19 and 22 respectively. Without the fifth observer the remaining pool has code 383. The [rival table](examples/evidence.json) supplies ellipse 19 for that pool. Winner numbers and ellipse numbers index different tables.

The ledger and both programs help inspect this result. The proof inputs are the formal definitions, the earlier checked lemmas and the two literal rosters, which the provers recompute. No theorem assumes the CSV is correct.
