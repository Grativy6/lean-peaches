# The callback

[Open the inspector](index.html) · [One-page exercise](example.pdf) · [Why it works](ARGUMENT.md) · [Proof and replay map](MAP.md)

A buyer has put an invoice on hold. The original sender can answer a few questions. **What is the least they have to confirm to identify the right order?**

| How the parties agree to verify it | Shortest worst-case response |
| --- | ---: |
| Pick individual lines before seeing the delivery | 3 answers |
| Pick individual lines after seeing the delivery | 2 answers |
| Agree on a fixed summary instead of individual lines | 2 bits |

This exercise uses eight legal orders, one check bit calculated before transmission, at most two changed positions and accurate replies from the sender. It counts reply bits. The cost of sending a question, contacting the right person, obtaining permission and checking their identity needs a separate assessment.

## Try it in one minute

1. Open [the callback](index.html) at 01101100. The gold triangle connects A, C and D. Inspect each letter. D survives because line 2 and the check K could both have changed.
2. Choose **Try lines 6 and 3**. A reply of 01 gives A, 10 gives C, and 11 gives D. Try 00. A reply fitting none of the orders is a reason to stop.
3. In **Inspect a group**, leave 1 and 2 selected. They work on this arrival and fail on 24 others. Choose **Find a hold these lines miss**, then **Use 1, 2, 4**.
4. Try **Two-bit label**. Start with one bit for whether lines 1 and 2 differ and another for whether lines 2 and 4 differ. This resolves all 112 held arrivals. Give two non-opposite orders the same label and watch the score fall.

## What the counts mean

| Remaining senders | Distinct held arrivals | Individual line answers needed if chosen now |
| ---: | ---: | ---: |
| 1 | 32 | 0 |
| 2 | 48 | 1 |
| 3 | 32 | 2 |

A hold is a request to look again. In 32 cases the stronger promise of at most two errors and the full catalogue already settle the answer. The other 80 need new evidence. The 112 arrivals are distinct bit patterns, not counts of orders or real error frequencies.

## Carry it forward

**Save CSV** preserves the exact eight answers. It omits the selected strategy, trial reply and any claimed identity of the sender. The [portable reader](MAP.md#replay) reconstructs the first shortest line list in increasing order, the answer possibilities, and the fixed labels.

~~~sh
python3 -B certify.py three.csv --compare examples/three
python3 -B certify.py callback.csv --save new-review
python3 -B certify.py callback.csv --compare new-review
~~~

A reviewer should first check that the catalogue is complete and K traveled with the order. A received word cannot establish those facts. The reader does not contact anyone. It cannot tell who answered or whether a reply was authorized or accurate.

## Unresolved

[What does the question itself reveal?](NEXT.md)
