# Two extra questions

[Try the three plans](index.html) · [Printable example](example.pdf) · [Read the proof](ARGUMENT.md) · [Replay map](MAP.md)

**38 is the exact minimum** for the worst sender’s bill when the pair of positions 7 and 6 changes twice as often as each other pair. This closes the previous 37–60 interval for the same eight orders and the same one-round question model.

| What the clerk pays | Sharp minimum |
| --- | ---: |
| Bill for A and H, counting each of the 28 pairs once | 38 each |
| Bill for each of B through G | 36 each |
| Largest of those eight bills | 38 |
| Expected number of questions under the stated odds | 38/29 per order |

One rule attains all of these bounds at the same time. The clerk asks at most two questions on any individual order.

## Try to spend 37

Open the inspector. Order A has arrived with changes to lines 5 and 4. It is already the only possible source.

1. **36 · Shortest** stays silent. That makes silence more likely for A and H than for the other six sources.
2. **37 · Try one** asks about line 2. Silence now matches, but the bystander can spot a difference in how often line 2 is requested.
3. **38 · Optimal** asks for lines 2 and 7. Each row of the request table now has identical counts across the eight sources. Try **See H’s exception** to find the only other delivery where this rule adds questions.

The 37 example illustrates one failed policy. The [lower bound](ARGUMENT.md#why-37-cannot-work) rules out every policy within that budget, including ones the search never considered.

## What stays private?

The clerk selects an ordered list of individual line numbers using only the delivery. A bystander hears that list, including silence. They cannot see the damaged record or hear the sender’s reliable reply. The entire distribution of what they hear must be identical for all eight sources. The claim covers a single transaction under the stated common odds. Extra observations, inaccurate replies or a changed error distribution need a new check.

The reviewer can see the source on the demonstration screen. A saved CSV includes the original order and error pair so a reviewer can reproduce the event. It is deliberately more informative than the bystander’s view.

## Carry an example

Use [the replay tools](MAP.md#replay) and keep the input file separately. The generated record includes both the original shortest rule and the optimal private one.

~~~sh
python3 -B certify.py extra-a.csv --compare examples/extra-a
python3 -B certify.py two-extra.csv --save new-review
python3 -B certify.py two-extra.csv --compare new-review
~~~

## Unresolved

[Do the two extra questions have to land in these exact places?](NEXT.md)
