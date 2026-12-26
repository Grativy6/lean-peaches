# Right answer. Right time?

[Try the order](index.html) · [Sample invoice](visible.tsv) · [Receipt and objection](examples/demo/review.json) · [Proof map](MAP.md)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. A buyer asks whether following a specified process would produce the proposed list and justify each decision. Keep the original records. This tests a conditional statement about a procedure. Actual conduct needs evidence of its own.

## Was that reason available yet?

“We kept quote A because only A matched the cut charge.” A reviewer opens the final list. The explanation checks out. Then someone finds an earlier copy.

| Item | Invoice | A | B | C |
| --- | ---: | ---: | ---: | ---: |
| Plate | 450 | 460 | 450 | 460 |
| Cut | 120 | 120 | 130 | 120 |
| Finish | 270 | 270 | 270 | 275 |

A test asks whether **one** quote agrees with the bill on all inspected items. The buyer can inspect up to two items together. Try each quote once. Remove it when every current yes would still have at least one match.

- **A first.** A and C both match cut. A and B both match finish. Only A matches the pair. Keep A for the pair, B for plate, then drop C.
- **C first.** Everything C can match is already covered by A. Omit C. Now cut alone really does distinguish A.

Both routes leave A and B. The same sentence about A is true at the end of both routes. It explains the first decision about A on only one of them.

Open the exercise. Change **A first** to **C first**. Or leave A first and click **Use checked reasons**. That changes the evidence for the decision while leaving the list alone. In **Same-size fix**, another single item is enough.

## The rule a second reviewer can use

Start with the original comparisons, the review limit, a strict order containing each quote once, and the proposed list.

1. **Check every original yes.** At least one survivor must match that same test.
2. **Check every survivor.** Supply one test the survivor passes. Every other original passing it must have been omitted and must come earlier in the order.

These conditions are necessary and sufficient for the specified order to give the proposed outcome. At an omission, the final list still offers every required match. At a keep, every competitor on the stated test has already left. Induct on the turns. Conversely, actual keeps have an unshared test at that moment, and omissions cannot erase the last match. There is no need to preserve a stack of intermediate spreadsheets.

Without the timing requirement, the same conditions characterize lists reachable under **some** order. Test all omissions first and all survivors last. When the outcome is fixed, moving an omitted quote earlier past a survivor or reordering adjacent quotes of the same status is safe. Some other swaps also work.

The distinct-turn assumption matters. With two interchangeable rows and only the empty test, each row looks dispensable while the other is present. Simultaneous decisions on one snapshot can drop both and lose a yes. Sequential review always leaves one.

## Try a handoff

The portable kit includes the two proof systems’ sources, verification records and a local replay script. With the [tools in the map](MAP.md), compare the original receipt against the visible source. Then try the same reason under a different order.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 2 --order 1,2,3 --tickets 1,1,0 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 2 --order 3,1,2 --tickets 1,1,0 --save later-turn
~~~

The first command verifies an **objection**. Its status is `late`. The second gets `ok`. A successful proof run can support either conclusion. Use `--require-valid` when a caller should exit with status 2 for a checked objection. Other errors remain failures of the replay.

A ticket contains one code per original quote in column order. Zero requests omission. An asterisk asks the reader to find a reason. Positive codes label full-size selections of items in increasing numeric bit-mask order, low bit for the first item. Intersect that selection with the items the quote matches. With the sample cap, code 1 is plate plus cut, code 2 is plate plus finish, code 3 is cut plus finish. For A the first card leaves **cut**. The checked correction changes A’s 1 to 3.

Supply `--tickets issue` with an approved sheet to obtain a fresh vector. A quote’s code need not minimize the number of actual comparisons. Shortest examples are listed separately. Preserve original bytes and human choices. Even an abstract agreement pattern may be sensitive.

## Unresolved

The same list can be supported by many schedules. If only the relative order of the omitted quotes is known, how many complete orders could lead to the list?
