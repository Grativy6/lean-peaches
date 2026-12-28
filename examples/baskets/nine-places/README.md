# Nine places

[Try it offline](index.html) · [One-page example](example.pdf) · [Proof and counting argument](ARGUMENT.md) · [Evidence and replay](MAP.md)

**Yes, exactly nine ways to place the two extra questions for A and the two for H while keeping the six other bills at 36.** A and H each have three independent choices. Their two questions must travel together. No valid private rule can split them across two different deliveries while meeting both minima.

| Which rule are we enforcing? | Sum for A and H, each | Sum for each other sender | Average per sender | Length placements |
| --- | ---: | ---: | ---: | ---: |
| Best largest bill and best mean | 38 | 36 | 38/29 | 9 |
| Best largest bill, outside the nine | 38 | 38 | 40/29 | 856,064 |

The **38** in the first two columns adds up all 28 possible pairs once per sender. The average counts 76 twice, for 29 units of weight. Both provers establish the nine, a tenth example and the gap between the means. The larger count comes from a [separate matching argument](ARGUMENT.md#counting-the-other-placements) and executable checks.

## Try the one-delivery test

1. Pick any square on the grid. Try **A** with flip **76**. The clerk stays silent.
2. Switch to **Same cap, higher mean**. On the same delivery, the clerk asks about lines 2 and 7. All six middle bills go up, but the highest bill still reads 38.
3. Open **Can the listener single out a sender?** Compare the rows, including the silence column. Then try the next shared delivery. Two senders can spend their second question together.

For any rule already known to recover the order, preserve privacy and fit the cap, the length on that one delivery identifies the family. A single observation by itself cannot certify those prior promises.

## What counts as one placement?

A placement says how many individual lines the clerk asks about on each of the 112 reachable damaged records. Two rules asking different line numbers at the same lengths share one placement. The demo shows one working choice of lines for each placement.

There are eight possible original orders. Exactly two distinct positions change. The pair 76 has weight two, each other pair weight one, with the same odds for every sender. The clerk sees only the damaged word, sends one deterministic list of line numbers and receives an accurate private reply. The bystander hears the entire ordered request or silence. Privacy means its distribution is identical for every sender. The reviewer’s controls deliberately show more than the bystander can see.

## Unresolved

[How much freedom do the actual line numbers have?](NEXT.md)
