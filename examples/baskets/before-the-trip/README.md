# Before the trip

[Open the offline inspector](index.html) · [Printable example](example.pdf) · [The counting argument](ARGUMENT.md) · [Proof and replay map](MAP.md)

**Can a receiving clerk repair every single typo and flag every double if the clerk calculates the check bit after delivery?** On this invoice, no. A sender can meet both promises with one bit calculated before the mistakes and carried with the original order.

## Try the three stories

Seven rates descend from 7 to 1. Pay a rate once for a 0 and twice for a 1. Exactly eight orders cost 42. The screen names them A through H. K is the parity of the replies on lines 3, 5 and 6. Write 1 for an odd number of ones.

| Order | Original seven | Changes to reach 0110110 | Original K |
| --- | --- | --- | --- |
| A | 0011110 | Lines 6 and 4 | 0 |
| C | 0110011 | Lines 3 and 1 | 0 |
| D | 0110100 | Line 2 | 1 |

1. Start with **Seven alone**. Switch between the three senders. To correct the single typo from D, the reader has to say D every time it sees those seven bits.
2. Choose **A** and **At dispatch**. The full arrival is now 01101100. The reader holds. Click the alternative sender **D · 2·K** below the distance table. Even the check field could have been mistyped. All three orders are still possible at two changes.
3. Choose **A** and **On arrival**. The clerk computes 1 from the already altered answers. The eight positions look just like a single typo from D. The original seven carry the same ambiguity as in step 1.
4. Open **Inspect a group** and choose **First failures** to try every first wrong answer for the displayed source. Below it, change the design of K or try an irregular list of orders.

## What a checker can promise

| Input to the receiver | Single changes repaired | Double changes held | Double changes filed incorrectly |
| --- | ---: | ---: | ---: |
| Seven answers | 7/7 | 12/21 | 9/21 |
| Eight with K sent | 8/8 | 28/28 | 0/28 |
| Seven with K recomputed, then judged as eight | 4/7 | 15/21 | 6/21 |

Counts are per source on this invoice. Each changed position toggles once. A clerk accepts a legal order at distance zero or one and otherwise holds. The third row loses three promised single repairs. The apparent improvement from nine to six wrong filings comes with that price. Every reader that really keeps the single-repair promise using only the seven received answers is forced into at least nine mistakes on the double layer, even after local processing.

Only two of the 256 possible assignments of one extra bit meet both promises. They exchange the labels on the same column. With that bit sent, the first unavoidable mistakes move to three changes. Now **24 of 56** are forced, the same fraction **3/7** as before. [Why the fraction returns](ARGUMENT.md#the-deletion-average).

## Carry the case

**Save CSV** keeps the declared mode and delivered bits. It leaves out the sender and the simulated error positions. The file can still reveal sensitive answers. The [check tools](MAP.md#replay) run separately from the page.

~~~sh
python3 -B certify.py checked.csv --compare examples/checked
python3 -B certify.py invoice-before.csv --save new-review
python3 -B certify.py invoice-before.csv --compare new-review
~~~

The recipient cannot establish from the answers alone when the check was calculated. This exercise assumes a declared workflow, a complete catalogue, fixed positions and substitution errors. It does not authenticate the source, decide a commercial dispute or estimate a real error rate.

## Unresolved

[When the clerk holds, what is the shortest useful callback?](NEXT.md)
