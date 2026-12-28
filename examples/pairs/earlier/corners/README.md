# Three corners

**[Try the two experiments](index.html)** · [Argument](ARGUMENT.md) · [Proof map and replay](MAP.md) · [Read the comparison](CARD.md) · [Carry it](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. This is a local companion to **Gen 2 #152, The Pitch and the Weld**. Chris asked the original question. The [original study](origin/Source.txt) credits Hearthline (ChatGPT) for its mathematical work. Its [selection and credit](origin/selections.json) stay attached.

> What's necessary AND sufficient to distinguish competence from the ability to convince someone you're competent?

We use the original, narrow meaning of those words. Competence means meeting every specified job standard under stable conditions. Winning the vote means that a particular person who would have said no without the pitch says yes with it. Both are yes-or-no answers.

### Try this first

A welder can cut, weld, do both or do neither. We can test a job or retrieve a matched vote. The person who heard the pitch said yes. Suppose all four possible pairs of answers about ability and the pitch still fit.

Does knowing which pairs are possible tell us how many questions we need? Open [the workbench](index.html#desk). Try **Allow everything**, then **Point to a fault**. Look at the workers in each column. Add one false pass and one false failure. Keep a result and your objection together.

### What survives

If the only restriction is on **pairs of answers**, dropping one of the four costs just as much in the worst case as keeping them all. Either diagonal makes one control sufficient. Lean and Rocq prove this for all live job records with the stated total error limits.

If the restriction can mention **which job fails**, even the complete set of answer pairs can hide a saving. Both proof systems check the two-job witness. The [last part of the argument](ARGUMENT.md) gives a general way to price such permissions on paper. [Python and Rust](CARD.md) check 38,619 rows across the original verdict, adaptive tests and worker permissions.

## Unresolved

What supplies a valid matched vote, stable conditions and reliable permissions in a real evaluation? The mathematical price presupposes that evidence. Neither a persuasive talk nor a successful proof replay establishes it.
