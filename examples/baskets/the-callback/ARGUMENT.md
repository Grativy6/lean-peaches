# Three prices for the same hold

[Start](README.md) · [Inspector](index.html) · [Lean](lean/TheCallback.lean) · [Rocq](rocq/TheCallback.v)

## Which orders are legal?

Each rate from 7 down to 1 can be paid once or twice. A 1 adds that base price to the minimum of 28. A total of 42 leaves precisely the eight orders below. K is the parity of lines 3, 5 and 6, calculated before the trip and attached as the last bit. K is also subject to error.

| Order | Seven answers | K | Opposite | Two comparison bits |
| --- | --- | ---: | --- | --- |
| A | 0011110 | 0 | H | 10 |
| B | 0101101 | 0 | G | 11 |
| C | 0110011 | 0 | F | 01 |
| D | 0110100 | 1 | E | 00 |
| E | 1001011 | 0 | D | 00 |
| F | 1001100 | 1 | C | 01 |
| G | 1010010 | 1 | B | 11 |
| H | 1100001 | 1 | A | 10 |

Every two distinct sent words differ in four or eight places. The eight-place pairs are opposites. The reader accepts a unique order within one change and otherwise holds. For a held delivery and a two-change limit, a possible original is exactly two changes away. The current study counts those candidates for the displayed catalogue. Earlier [distance and recovery results](lean/pinned/BeforeTheTrip.lean) supply the separation and warning rules.

## Why the list ends at three

For any two candidates, their two sets of wrong positions must be disjoint. Overlap would put the original orders less than four positions apart. Neither can be the opposite of the other.

Suppose four candidates survive. Their four pairs of errors partition the eight positions. Take the two positions assigned to one candidate. Across the four candidate orders those positions then have the same dissenter. The two columns are either identical or exact opposites on these four rows. The four rows contain one member of each opposite pair, so the relation extends to all eight. Inspect the table. It has no such pair of columns. This rules out a fourth candidate.

For the multiplicities there is also a short geometric argument.

1. Pick any three orders with no opposite pair. Take the majority in each position. The three counts of dissenting bits add in pairs to four, the distance between each pair of orders. Each count must be two. Conversely, disjoint error sets force every common delivery to be that majority. The triple occurs once.
2. Pick any two non-opposite orders. Their six possible common deliveries choose two of the four disagreements. Four have a third candidate, one for each order outside the two opposite pairs. The four triples yield different deliveries because a fourth candidate is impossible. The pair alone occurs twice.
3. Each individual order has 28 ways to change two positions. Six pairs containing it contribute twelve deliveries. Twelve triples containing it contribute twelve more. The order is alone in the remaining four.

There are 8 vertices, 24 edges and 32 triangles. Put opposite labels at the positive and negative ends of four coordinate axes. The nonempty candidate sets are precisely the vertices, edges and triangular faces of this four-dimensional cross-polytope. Its four-vertex facets never appear. This describes **which labels go together**. It does not assign geometric meaning to drawn lengths.

This argument and the formal calculation take different paths. The proof readers use all 256 deliveries and all 256 possible membership masks. They check the multiplicity rule for every mask, including 144 empty distance-two lists. Those empty lists comprise eight clean deliveries, 64 single errors and 72 words outside the two-change promise. The last split is checked in the executable cases.

## Pick questions after delivery

A singleton needs no call. Two different orders disagree on some original line, so one answer suffices. With three possibilities, pick a line on which they differ. One order separates from the other two. Pick another line separating that pair. Both questions can be chosen before hearing the first reply. Two are necessary in the worst case because one binary reply cannot name three orders.

The arrival 01101100 illustrates why damage to K matters.

| Source | Sent | Flipped | Lines 6 then 3 |
| --- | --- | --- | --- |
| A | 00111100 | 6, 4 | 01 |
| C | 01100110 | 3, 1 | 10 |
| D | 01101001 | 2, K | 11 |

The default reader instead selects lines 1 and 2, the first shortest pair in numerical order. Both choices work.

## Commit to fixed replies in advance

Two orders can share a held delivery exactly when they are not opposite. A fixed summary succeeds exactly when every pair of different orders that can meet gets different labels. In particular the first four orders can all meet pairwise, so four labels are necessary. Four suffice by giving each pair of opposites one label. If there are only four available, each opposite is barred from the three other labels and must reuse its partner's. Permuting those labels gives 4 × 3 × 2 × 1 = 24 assignments. The displayed comparison bits realize one.

Any nonempty list of fixed line choices already distinguishes every opposite pair. To work on every hold, that list must therefore distinguish all eight orders. Three bits are necessary. Testing all increasing triples gives exactly **124, 127, 147, 247 and 356**. These are precisely the five faces of the balanced-pair graph from the earlier seven-line experiment.

| Fixed individual lines | Holds resolved |
| --- | --- |
| None | 32 of 112 |
| One | 56 of 112 |
| Two | 80 or 88 of 112 |
| Three | 100 or 112 of 112 |

These counts use distinct deliveries. Counting the source and the changed positions separately gives 32 + 2 × 48 + 3 × 32 = 224 events. The exercise gives no empirical distribution over either collection.

## Whose decision remains?

The maths certifies what follows from the price rule, fault bound, and reliable reply assumption. The person operating the system must establish that they have the right catalogue and the right source, and decide whether asking for the information is appropriate. An unverified answer, conflicting reply or impossible arrival calls for further evidence.
