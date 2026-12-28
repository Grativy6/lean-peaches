# Three different explanations

[Experiment](index.html) · [Formal statements](MAP.md) · [Rules and replay](README.md)

## Fix the question

Our simulated sunflower has eleven labelled x changes and four labelled y changes as the position display advances in tenths. The time of each change is the fraction of maximum clearance on the sweep, rounded to twelve places. A time cell is closed at both ends. Coordinate functions increase strictly and have the form P/H and Q/H with real polynomials of degree at most two and H positive on the sweep.

Winning means that after any one labelled event goes missing, every compatible eligible motion must trace a nondegenerate hyperbola. Other observations must be preserved, with no additional information from absent labels.

A member of the full 410-design losing family may still rule out many alternative motions. We deliberately choose from that full family. The 31 special losing designs used to prove the earlier pool minimum have the opposite pair property. Every two different members of that particular subfamily already win together.

## Keep the erasure fixed

The three observers share X1 through X4 and every y event. They add X5, X8 and X9 respectively. The common x mask is 15, with the lowest bit assigned to X1. Set union is bitwise OR.

| Observers | Mask | Extra x labels | Example after erasing Y4 |
|---|---:|---|---|
| A | 31 | X5 | Ellipse 18 |
| B | 143 | X8 | Ellipse 18 |
| C | 271 | X9 | Ellipse 19 |
| AB | 159 | X5 X8 | Ellipse 18 |
| AC | 287 | X5 X9 | Ellipse 19 |
| BC | 399 | X8 X9 | Ellipse 21 |
| ABC | 415 | X5 X8 X9 | Proper hyperbola required |

The three ellipse certificates are in [EscapesIII.lean](lean/EscapesIII.lean) and [EscapesIII.v](rocq/EscapesIII.v). They fit larger sets with masks 255, 383 and 495. Restricting to the reported observations preserves the same alternative motion. Each ellipse is nondegenerate, both coordinates increase, and the times of all required threshold changes agree. Only one of the 31 listed witnesses covers each pair, which makes no uniqueness claim about every possible ellipse.

## Why the three together win

Of the 52 proved winning x quintets, exactly one is contained in mask 415. It is mask 405, X1 X3 X5 X8 X9. With all four y labels this is winner 19. Winner and ellipse numbers are separate lists. Each of the three observers supplies a different indispensable label of this quintet. X2 and X4 can be discarded before the loss.

After any single erasure from the union, the winning design either remains intact or has at most one erasure of its own. The earlier [winning proof](lean/Winners.lean) therefore supplies the full verdict. This includes erasing X5, X8 or X9. Removing an observer before asking for erasure protection is a different operation from consuming the one allowed erasure.

## Why the ellipses have to change

If the same motion explained two different pairs with Y4 missing, it would meet the union of the two pairs' x constraints and the same three y constraints. That would explain ABC with Y4 missing, a contradiction. The proof uses the full rival predicate, so the argument holds for all eligible rival ellipses.

Equivalently, take the sets of listed ellipses compatible with each single record after the erasure.

| Observer | Compatible witness numbers |
|---|---|
| A | 6, 18, 19, 20 |
| B | 18, 21 |
| C | 19, 21, 22 |

Every pair of sets intersects. Their three-way intersection is empty. The [earlier completeness result](lean/FiftyTwo.lean) licenses this catalog test for the original bend. In a new model, running out of listed counterexamples alone would be insufficient.

## Seven is sharp

Two distinct five-element sets have at least six labels in their union. If C contributed no additional label, the triple would have exactly the same record as AB. Since the pair loses and the triple wins, at least one additional x label is necessary. The example attains seven. The four fixed y labels make eleven distinct pooled events before erasure.

## Finite companion calculation

We checked all 11,402,920 unordered triples of distinct losing designs. Python looks for a winning core in the union of each group. Rust intersects sets of matching ellipse witnesses. Both return the same ordered list of 109,355 qualifying triples. The programs use the two tables of the previous study, checked against the archived proof texts.

| Distinct x labels in the union | Qualifying triples |
|---:|---:|
| 7 | 647 |
| 8 | 27,072 |
| 9 | 78,990 |
| 10 | 2,646 |
| 11 | 0 |

The formal result concerns the named example and minimum. These population counts are separate reproducible computations.
