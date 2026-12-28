# The price of one bit

[Take the call](index.html) · [Print the River and Hill exercise](example.pdf) · [Follow the argument](ARGUMENT.md) · [Replay](MAP.md)

A branch has sent the two highest distinct numbers on a stack of slips. The buyer needs to know how many smallest cards exist. Do those two numbers settle it? If a call is necessary, which question should the buyer ask?

## One question on the order form

Start with **288** and **280**. The gap is eight. Divide 288 by eight and you get 36.

- Arrange 36 dots as a six-by-six square. This permits **eight** smallest cards.
- Arrange 36 dots as eight rows of a triangle. This permits **four** smallest cards.

Both are actual possibilities. The extra question is **did 288 and 280 appear equally often?** Yes selects four. No selects eight. You can withhold the answer. The page leaves both possibilities open.

Try **Same ratio, odd gap**. The highest value is 36 and the next value is 35. The same pictures still fit the ratio, but half a card is impossible. There is exactly one answer and no need to call.

Try **One changed count**. No office following these rules can have 73 and 70 as its two heights. Ask the clerk to recheck the source. An answer to the extra question cannot repair that input.

## The rule for a buyer

Write H for the highest entry and J for the next distinct entry. Use J=0 if every slip is identical. D=H−J must be positive. The scale M is the number of smallest cards.

| Arithmetic that succeeds | Candidate scale |
| --- | ---: |
| H = D·c² for some integer c ≥ 2 | D |
| D is even and H = D·d(d+1)/2 for some integer d ≥ 1 | D/2 |

Keep all successful rows. If neither succeeds, request a correction. If one succeeds, use its answer. Only when both succeed does the equal-frequency question decide between two possibilities. These statements cover exact integer reports under the supplied model. A compatible explanation need never have happened.

## What is on a slip?

Each office has chains of at least two drawers. A lamp over a neighboring pair says that at least one of them is empty. A card is a complete list of empty drawers consistent with those lamps, with at most half the drawers empty, rounded down. Use each possible card once. There must be an odd number of odd chains, at least three.

A smallest card has as few empty drawers as possible. For every drawer absent from **all** the smallest cards, count appearances on cards with one extra empty drawer. Put each count on its own slip. Names are omitted and repeated counts are kept. Only the highest two distinct values travel to the buyer in this exercise.

## When do two offices look alike?

| What the two offices must share, despite different scales | Earliest common drawer count |
| --- | ---: |
| Both heights and total drawers | **37** |
| Both heights, total drawers, number of slips and copies of the highest value | **51** |

At 51 drawers, River and Hill each send 24 slips. Each sends two copies of 288. River sends four copies of 280 and Hill sends two. All five reported quantities agree. The relationship between the two frequencies settles the scale.

Choose **Same office size** to inspect the shorter construction. Choose **Next overlap** to step out to a larger pair. These are minima for the specified ratio and information conditions. A particular pair of raw heights may force a larger office. A supplied office size can eliminate candidates. The two-height reader deliberately consumes just H and J.

## A boundary for the order

**There is no finite stock guarantee from those two values alone.** For any feasible report the proof builds arbitrarily large offices with the same number of smallest cards and the same heights. Even after learning the scale, the buyer needs more evidence to stock one part per drawer. Use the **Add two short chains** button to inspect a family of larger examples. Basket 58 explains what the full second envelope would buy.

The price here counts extra yes-or-no answers after the two heights. It excludes the work of collecting the counts, routing a call, checking its source and preserving a record of the reply.

## What can be carried

Save the two inputs with **Save CSV**. A review proves the complete scale menu and the meaning of both replies when the menu contains two possibilities. Your answer in the viewer is hypothetical. It is deliberately omitted from the input CSV. With the [listed tools](MAP.md#replay), compare the default report or build a new receipt.

~~~sh
python3 -B certify.py river.csv --compare examples/river
python3 -B certify.py heights.csv --save new-review
python3 -B certify.py heights.csv --compare new-review
~~~

## Unresolved

[How often does the clerk have to call?](NEXT.md) The wider edit-correction problem is also open in this edition.
