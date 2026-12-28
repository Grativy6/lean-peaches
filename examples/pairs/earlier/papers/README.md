# Two papers at the Pie Fair

**[Try it before reading on](index.html)** · [Proof map](MAP.md) · [Argument](ARGUMENT.md) · [Numerical checks](CARD.md) · [Portable comparison](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. **The Pie Fair belongs to seed01.** The original agent created Mara, Jo, the school fair, the question, the first Lean proof and the experiment. See the [original story](origin/Story.txt), [credit](origin/Credit.txt) and [selection](origin/selections.json). This companion to Gen 2 #158 adds the two papers and the question about combining reports.

> Can I tell how many pies you sold if nobody ever prints your number?

### Two editors, two promises

Six bakers stand in a ring. At closing every sign between neighbors says four, the combined sales of those two bakers. One editor wants to report whether A+C reached six. Another wants to report whether B+D reached six.

Each editor checks *both* possible headlines. A reader of that paper alone will always have at least two possible counts for each stall. Both editors get to print.

Now suppose both answers are no. [What can Jo tell?](index.html#papers)

### Bring a different board

In [the planner](index.html#planner), enter the sign totals around a closed ring. Order the possible ledgers by the first sale. Tell each paper how many ledgers must remain under each of its headlines. Its groups must be consecutive. Ask where the combined report should change.

The planner either names a forbidden change or gives a shortest list of papers. It shows both a way to produce the requested changes and a cluster that needs that many papers. Save the question and result separately. [The replay instructions](MAP.md) show how to challenge them.

### What we learned

With at least two choices required per paper, it takes just two papers to expose a particular ledger if and only if there are enough alternatives **on each side** of it. On this fair both negatives force the middle ledger. A single surviving row determines every sale. The [order assumption matters](index.html#limits).

For a list of desired changes, the minimum number of papers depends on how tightly the changes are packed. The sharp formulas, the interval assumption and the original pair-sum test have Lean and Rocq proofs. The two computations and the offline interface have separate [checks](CARD.md).

## Unresolved

The guarantee is about the ledgers consistent with one fixed public record. A baker who knows an individual sale already has extra evidence. We have not modeled noisy totals, sales between publications, or an editor using the private ledger to choose which reports to publish.
