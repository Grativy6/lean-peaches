# The cost of a quiet call

[Try the experiment](index.html) · [Print one page](example.pdf) · [Mathematical argument](ARGUMENT.md) · [Proof and replay map](MAP.md)

**Do uneven error odds force the clerk to double the number of questions?**

It depends on the promise. The shortest plan costs **36** and works for some uneven odds. One plan that must keep the same visible request frequencies across sources for **every** common distribution costs exactly **72**. Both bounds are attainable. Even a single specified distribution extremely close to uniform can force 72.

These are totals for one original order, counting each of the 28 possible pairs of errors once. The two numbers do not predict a factor of two in the observed average.

## Try three switches

1. **Double 7 + 4.** One error pair receives weight 2 and the other 27 each receive weight 1. The shortest plan works. Every order stays silent in 4 of the 29 weighted cases. The weighted average is 37/29 line confirmations.
2. **Double 7 + 6.** Now silence occurs with weight 5 for A and H, and 4 for the other six orders. The short plan leaks a clue. Switch to the all-weights plan. Its mean is 75/29. Another plan designed for just these odds might do better.
3. **Almost even.** The weights differ by less than half a percent. Each subset has a distinct sum. Exact equality under this one distribution already forces the all-weights rule. Inspect the counts underneath the rounded percentages.

Choose a pair of positions to change its weight. Select an order from A through H. Use **Same arrival** to see different histories behind identical delivered bits. The browser computes all quantities offline.

## Whose promise?

A buyer observes an eight-bit invoice. The clerk asks the original sender for a single list of individual line confirmations. The sender answers reliably. A bystander sees exactly which lines were requested, including when no request was made. The bystander does not see the invoice or the answers.

The fault pattern consists of exactly two different positions changing. The distribution of positions is common to the eight possible senders. The clerk must be correct for every allowed error, and must choose the request deterministically from the delivered word alone. We charge one unit per line requested.

Both rules keep the sender's identity possible under every visible request when every error pair has positive weight. Equal **frequencies** are a stronger condition. Extra information, different channels for different senders, a randomized clerk or a different kind of question would require a new analysis.

## Carry a case

The event CSV includes the original order and the names of the two changed positions. It is an exercise for a reviewer who may see both. The weight download contains only a command for the standalone reader. The [tool list and instructions](MAP.md#replay) cover both.

~~~sh
python3 -B certify.py silent.csv --compare examples/silent
python3 -B certify.py event.csv --save new-review
python3 -B certify.py event.csv --compare new-review
~~~

## Unresolved

[How much smaller can the guarantee get if exact equality is relaxed?](NEXT.md)
