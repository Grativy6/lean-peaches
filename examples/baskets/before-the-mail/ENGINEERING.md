# Carry the rule as well as the answer

[Try the delivery](index.html) · [Read the proof](README.md) · [Inspect the code](post.py) · [Proof inventory](MAP.md)

## A regression case for a handoff

A producer counts five-drawer chains. A consumer counts all slips. Either method is correct if both parties use it. A check that exercises each program only against its own convention can miss the disagreement.

Keep an independent copy of the delivered bags, the bits as received and the agreement about the rule. Run these from before-the-mail with Python 3. All examples use an empty A and the same B.

~~~sh
python3 -B post.py - 2,2,2,3,5,5,8,8,9 slips 1 --compare examples/slips-1.json
python3 -B post.py - 2,2,2,3,5,5,8,8,9 fives 1 --compare examples/fives-1.json
python3 -B post.py - 2,2,2,3,5,5,8,8,9 pooled 1 --compare examples/pooled-1.json
python3 -B post.py - 2,2,2,3,5,5,8,8,9 named 11 --compare examples/named-11.json
python3 -B post.py - 2,2,2,3,5,5,8,8,9 fives 1 --compare examples/slips-1.json
~~~

| Assumption | What the reviewer can establish | Exit |
|---|---|---:|
| Slips · 1 | File the 15-drawer manual. | 0 |
| Fives · 1 | Both 15 and 17 are two edits away. Hold. | 1 |
| Either convention · 1 | The one-error filing conflicts with a different two-error origin. | 1 |
| Named · 11 | Both histories need at least two edits. Hold. | 1 |
| Fives · 1 with the slips report | The proposed answer belongs to a different rule. Reject the report. | 2 |

Run each command separately in a shell that stops on nonzero exit. The last command is an intentional failure. [All 13 examples](examples) can be downloaded from the offline page. The command shown beside each answer replays that answer. For independent review, obtain the inputs and rule from outside the report.

## Format

Inputs are two comma-separated bags of unpadded positive decimal integers. The empty bag is a dash. The wire is a string so that 01 stays distinct from 1.

- **plain** uses a dash for no check. **slips**, **fives** and **chains** use 0 for an even count and 1 for an odd count.
- **pooled** admits both slips and fives. It considers every convention compatible with the bit and edit budget.
- **named** takes two bits. The first names the convention, 0 for slips or 1 for fives. The second is the check. Either may be wrong. The receiver prices both choices, including the cost to change the first bit.

The reader supports at most 23 delivered slips with values up to 1,000,000. Any admissible original within two edits has at most 25 slips. The Python reader uses the existing [bag search](../the-lost-slip/lostmail.py). Results in before-the-mail/1 include rule, wire, received bags, verdict and candidate list. Each candidate gives the sorted lengths, slip edits, minimum total price and all original wire values attaining that price. A tied wire choice may leave just one candidate manual.

An arrival **files** when one manual within one edit is the sole candidate within two. **Hold** means all candidates require two. **Conflict** means filing at one or zero could select the wrong manual under another explanation within two. **Outside** means the experiment admits no original. The last three return 1. A malformed input or failed comparison returns 2. A valid review may therefore conclude outside. No report by itself justifies the error assumption.

The comparison preserves array order in the report, allows reordering of fields, rejects duplicate keys and keeps JSON types distinct. The [regression suite](test_post.py) checks a harmless shuffle, borrowed claims, altered field types, omitted alternatives and a false filing. It is a local data check. The source, the operator who chose the convention and the reliability of that choice require separate evidence.

## A second instrument

Under [Which reader ran?](../which-reader/MAP.md), three revisions and two build profiles gave six witnessed builds. The edit and information responses each had one class. An intentional error revealed two classes. The observed main files gave four. The last two revisions still agree byte for byte within each profile.

The [Readers page](index.html#builds) lets a user choose the target separately from the receipt and the witness. On the recorded six rows, the successful edit plus a main-file label cannot identify every revision. When the reader already has the main file and a witness knows the build row, a one-bit report suffices.

In the triangle control, receipts admit AB, BC or CA. The sender who sees the receipt can say first or second. A witness who can see only the letter must keep all three letters apart. Knowing the receipt changes the alphabet from three labels to two.

The finite comparison tests 247,254 combinations of hypothetical observations against six target partitions. In 1,728 cases the witness needs a larger alphabet without the receipt. The [program comparison](results/rows68.json) uses the saved table. A fresh Linux launch is a separate experiment requiring the local checkout and cached build dependencies. Its [original procedure](../which-reader/experiment.py) observes the child’s main file before supplying the input. The retained data cannot establish that a later launch took place.

## A proposed bench test

Keep the same physical payload and introduce two approved firmware revisions with deliberately different check conventions. Test each matched sender and receiver, then cross them. Record the mode selected, bootstrap evidence identifying the running build, the bit at dispatch and the bit at arrival separately. Include a faulty selector. Require a visible disagreement when the convention is missing and either choice would change the action. A replay of the original result is a useful negative control.

## Unresolved

If the supplier and the observer rely on the same incorrect mode indicator, a green report can still faithfully repeat that mistake. How could an independent observation distinguish a wrong mode indication from a changed payload?
