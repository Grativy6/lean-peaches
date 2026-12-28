# The callback invoice

[Open the invoice](index.html) · [Print one page](example.pdf) · [Read the proof](ARGUMENT.md) · [Verify a request](MAP.md)

An accounts team has seven branch replies. The invoice says **42 units**. Can the buyer tell whether 42 is possible? How much must the office send to report the exact total? What could somebody learn about the individual replies?

This is a fictional price schedule. A line costs its base rate or twice that rate, depending on the reply. Each branch can answer independently.

## Try the seven calls

Start with the height cap at **512**. There are seven different reports that need a callback. The base charges in the displayed order are 7, 6, 5, 4, 3, 2 and 1. A yes (0) pays the base. A no (1) doubles it.

| Question | Answer |
| --- | ---: |
| Lowest possible total | 28 |
| Highest possible total | 56 |
| Possible totals, including both ends | 29 |
| Full reply histories | 128 |
| Histories totaling 42 | 8 |
| Fixed bits to report just the total | 5 |
| Fixed bits to report the entire reply file | 7 |

1. In [the reader](index.html), select **Next**. The seven replies change. The buyer’s code stays 01110 because the excess over 28 is still 14.
2. Select a pair of heights in the ledger. At 42, exactly four of the eight histories give that line a yes. Four give it a no.
3. Flip one reply. The total changes by that line’s base charge. If the next clerk can inspect only individual replies, skipping even one leaves two possible totals.
4. Select **Show lower endpoint**. The same five-bit format now reveals every answer. A short message alone does not guarantee confidentiality.
5. Select **595 · Before the new family**, then **Next cap**. One extra allowed height adds a report with a base charge of one. The unchanged invoice of 595 becomes impossible.

## Where those prices came from

An office in the preceding study has drawers arranged in chains. A card is one possible list of empty drawers under the office’s lamp rules. A smallest card uses the fewest blanks. The clerk records, for each drawer absent from every smallest card, how many times it appears on cards with one additional blank. The two largest distinct counts are the report H and J. If all the counts agree, use J=0.

Only reports allowing two different numbers of smallest cards need a call. The question is whether H and J occurred equally often. Yes gives (H−J)/2, no gives H−J. Charge **one unit per smallest card**. For this experiment, take exactly one independent branch per distinct tied report with H no higher than the chosen cap. Reports that already determine the answer are outside the invoice.

At 512 these are (504,490), (432,420), (360,350), (288,280), (216,210), (144,140) and (72,70). The two measurements label a report, while the price comes from their difference. The order starts with the largest shared ratio and, within that group, the highest base charge.

## Send the question, keep the answers local

**Save CSV** writes just the cap and submitted total. Try the [original input](middle.csv). With the [listed tools](MAP.md#replay), replay the supplied example or save a new review.

~~~sh
python3 -B certify.py middle.csv --compare examples/middle
python3 -B certify.py invoice.csv --save my-review
python3 -B certify.py invoice.csv --compare my-review
~~~

The verifier reconstructs the roster, the price interval, both bit costs and acceptance or rejection. For an attainable total, the generated proofs also check one complete reply vector. Your selected vector in the browser is never sent to the reviewer. Different possible histories can support exactly the same input.

A correct invoice under these rules establishes compatibility. Whether actual branch reports were truthful, whether the calls took place and whether someone owes the money depend on evidence outside the mathematics.

## Unresolved

[Can two known replies expose the other five?](NEXT.md) The effect of pooling several observations is a different question from the information in the total alone.
