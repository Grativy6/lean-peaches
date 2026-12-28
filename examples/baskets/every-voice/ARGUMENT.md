# A sunflower made of observers

[Try it](index.html) · [Rules](README.md) · [Proof map](MAP.md)

## The quartet

Each row contains five x labels. Every observer also keeps Y1 through Y4. We pool the labels, then allow one known time stamp to go missing. An observer is indispensable if dropping that observer before the test breaks the guarantee. A team is essential if it wins and everyone is indispensable.

| Observer | Shared x labels | Private x label | Mask |
|---|---|---|---:|
| A | 1, 2, 4, 6 | 3 | 47 |
| B | 1, 2, 4, 6 | 5 | 59 |
| C | 1, 2, 4, 6 | 8 | 171 |
| D | 1, 2, 4, 6 | 9 | 299 |

Set union takes the bitwise OR of the masks. X1 is the least significant bit. A and B give 63, or `111111`. All four give 447, or `110111111`. X7 is the gap.

| Observers retained | Missing private change | Matching checked ellipse with Y4 erased |
|---|---|---:|
| A B C | X9 | 18 |
| A B D | X8 | 19 |
| A C D | X5 | 21 |
| B C D | X3 | 23 |

All four together contain exactly one winning quintet, mask 405. It keeps X1 X3 X5 X8 X9. The four y changes are implicit. That quintet already guarantees the shape against any one erasure. Even if the lost stamp is X3, the full team wins. If A departs before the test, X3 is gone and the group still has to tolerate one erasure. It fails when Y4 is lost.

[All 15 nonempty groups](examples/quartet.csv) · [Explicit earlier ellipses](rocq/EscapesIII.v) · [The geometry of winner 19](lean/Winners.lean)

## Why five observers is the ceiling

Every successful x pool contains at least one of the 52 proved five-label witnesses. Pick any such witness. If an observer owns none of its labels exclusively, removing that observer leaves the witness in place. So **each indispensable observer must supply a private label to every winning five in the pool**. Conversely, if the pool wins and dropping any observer destroys every contained winning five, every observer is indispensable.

Private labels provided by different observers are distinct. One winning five can therefore support at most five indispensable observers. Larger teams can win, but someone can step away without spoiling the guarantee.

## Why the minimum is k + 4

Choose one private label per observer. No other observer has it. Any particular observer still needs four more x labels alongside their own. Those four are outside the k reserved labels. This gives at least k+4 in total.

At equality there are only four labels outside the reserved ones. Every observer must use all four. Each pair intersects in precisely those four labels. Conversely, if the team has that four-label common intersection between each pair, all the remaining singletons are disjoint and the union has k+4 labels. An arbitrary sunflower need not win. The equivalence is for essential teams.

The formal proof tracks how the union grows on each step, including when projected onto a particular winning witness. Its equality argument shows that a repeated label cannot be missing from another minimum row. The finite layer also proves the same shared-core rule for equal row widths within the eleven available x positions.

## One construction for every size

Within X1 through X9 there is exactly one winning quintet, K = {1,3,5,8,9}. The four remaining labels are F = {2,4,6,7}.

1. Pick k different labels from K. Give one to each observer as their private contribution.
2. Put the other 5−k labels of K in every row.
3. Choose k−1 labels from F and put these in every row too.

Every row has five labels. Every proper group misses at least one necessary label of K. The full pool contains K and has k+4 labels. The named families checked in both languages are below.

| k | Common x labels | Private labels in observer order | Distinct x count |
|---:|---|---|---:|
| 2 | 1, 2, 3, 5 | 8, 9 | 6 |
| 3 | 1, 2, 3, 4 | 5, 8, 9 | 7 |
| 4 | 1, 2, 4, 6 | 3, 5, 8, 9 | 8 |
| 5 | 2, 4, 6, 7 | 1, 3, 5, 8, 9 | 9 |

At five, the whole x mask is `111111111`. For the boundary case of one observer, a single winning design uses five labels but does not start out losing. The theorem `spectrum_law` includes that boundary, while `losing_law` imposes individual failure.

## Which counts are computational?

The two programs independently enumerate unordered minimum families. [The card](CRAB-APPLES.html) and [the full table](examples/minimum.csv) report that experiment. The count of 96 quartets is separate from the formal assertion that eight is necessary and sufficient.
