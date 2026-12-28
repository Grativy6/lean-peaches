# When a hold is the right answer

[Return to the desk](index.html) · [The theorem](ARGUMENT.md)

The eight-bit delivery 01101100 can arise from any of three valid orders with exactly two changed positions.

| Source | Sent | Changed positions |
| --- | --- | --- |
| A | 00111100 | 6 and 4 |
| C | 01100110 | 3 and 1 |
| D | 01101001 | 2 and K |

Our first expectation omitted D. Counting the check itself as a fallible position put D back. The hold tells us there is no clean or single-error explanation. It does not identify a unique original.

## A smaller callback

Suppose at most two positions changed, and the sender can now give reliable answers. Ask about line 6. Only A has a zero. If the sender says one, ask about line 3. Only D of the two remaining choices has a one.

The clerk can resolve this case by asking at most two questions. If a second clerk can answer a different kind of question, a short summary might work across many holds at once.

## Unresolved

Can the same two line questions resolve every hold where at most two changes occurred? What does a clerk gain by choosing the questions after seeing the delivery? What if the sender may answer about combinations of lines? A clean callback is an extra observation that needs its own justification.
