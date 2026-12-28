# Try two good readers against each other

[Open the desk](index.html) · [Argument](README.md) · [Replay](MAP.md) · [Standalone checker](guard.py)

Use this when changing a table that translates compact messages, for example a revision code or an engineering result tag. First decide which part of the record the receiving program must reconstruct. A local result here is an observation about two supplied tables.

## One-minute test

Keep [early.tsv](examples/early.tsv) and [late.tsv](examples/late.tsv) beside the reader in the examples folder. Run each command separately. A request for review returns 1 by design.

~~~sh
python3 -B guard.py examples/early.tsv examples/late.tsv --slip PriceLaw 2
python3 -B guard.py examples/early.tsv examples/late.tsv --slip BitsLaw 1
python3 -B guard.py examples/early.tsv examples/late.tsv --slip ColorLaw 3
python3 -B guard.py examples/early.tsv examples/late.tsv --slip ColorLaw 3 --valid-either
~~~

The first is a conflict. The second resolves to B01. The third appears only in the early book. With separately established evidence that one of the books issued the slip, the fourth resolves to B08. A slip absent from both stays unresolved under either policy.

Now try PriceLaw 2 with the early file in both positions, then with the late file twice. Each test passes. The first points to B34, the second to B08. This shared-input control is why the two references should come from the actual sending and receiving contexts.

## Your own tables

Give the reader two UTF-8 files. Each line has three tab-separated fields with no header. Put the short name first, its literal mark second, and an agreed stable subject ID third. Duplicate keys, empty fields and surrounding whitespace fail validation. Marks are strings. The reader treats 02 and 2 as distinct. Without --slip it summarizes the union. Exit 0 means resolved under the selected rule, 1 means review and 2 means invalid inputs. Keep the tables and the output where their contents are permitted.

The reader neither identifies the actual executable nor authenticates the files. Supplying the wrong book twice or assigning the same subject ID to different things defeats it. An older receiver that simply decodes a single available table may return a wrong answer without warning.

## A question about observation

Suppose an outsider can see one signal whenever this reviewer asks for help. On the known union of these books, the strict reader asks on 37 slips. If the sender is known, 19 remain possible. Under the valid-either promise there is a single reason to ask. A public request now singles out PriceLaw · 2 even with no message content visible. Extra triggers, hidden requests, unrelated traffic and unknown inputs change the observation.

The [checklist example](index.html#listen) shows another way to investigate the distinction. Treat the seven possible owners as seven indexed terms in ascending order, with B08 on the low bit. Two modules change in our chosen pair of books. The buyer relies on B24 and B26. If both lists were previously unknown, a listener sees the following choices.

| Public observation | Supplier lists | Buyer lists | Pairs |
|---|---:|---:|---:|
| Direct · 01000011 | 1 | 32 | 32 |
| Switch after one flag · 00001101 | 16 | 2 | 32 |
| Clear verdict alone · 1 | 128 | 128 | 2,187 |

The switched path tells the listener that the high supplier flag was zero. Two lower flags must also be zero because the buyer used those terms and the decision was clear. That leaves four free supplier bits and one free buyer bit. A listener who already knows the exact change list has only two possible buyer lists on this switched path.
