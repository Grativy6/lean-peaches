# Locked copies

[Try the exercise](index.html) · [Print one page](example.pdf) · [Review the proofs](MAP.md)

A buyer needs four kinds of evidence. North and South both supply A. West supplies B. East conflicts with the requirement. The two A records are locked. Can the buyer finish by revisiting just two existing records?

**No.** East needs attention, but the two locked copies and West leave only one old position that can take a new kind without losing B. Both C and D are missing. The cheapest possible mix is one recheck and one new observation.

This is a capacity test. Every proposed outcome must be supported by evidence of its own. Nothing in the exercise alters an input, predicts what a recheck will find or authorizes anyone to override a lock.

## Try the trade

1. In **Four records**, the two limits are one existing change and one new position. The conditional plan would need East to establish C and a new record to establish D.
2. Try **No room**. You still have two units to spend. Both are now reserved for existing records. The plan cannot fit.
3. Toggle South to open in the simulation. Keep North locked. Now the plan has space. Both **2 existing + 0 new** and **1 existing + 1 new** are cheapest mixes.
4. Try **Locked conflict**. No amount of extra evidence can make the existing contradiction disappear while its record stays fixed.

The unit here is one original position whose label changes or one additional observation. Rechecks that produce no change do not count toward this lower bound. Fieldwork can cost more.

## What the buyer can know before starting

Let **P** be the limit on changes to old positions and **A** the limit on additional observations. Count four things in the original file.

| Count | Meaning | Four records |
| --- | --- | ---: |
| F | Unlocked positions | 2 |
| U | Required kinds without a locked witness | 3 |
| B | Conflicting positions | 1 |
| M | Required kinds missing everywhere | 2 |

A compatible result exists in the model exactly when all four checks hold.

| Warning when the check fails | Required condition | Why |
| ---: | --- | --- |
| 1 | Every locked row is compatible | The same position must retain its label. |
| 2 | F + A ≥ U | Every kind lacking a locked witness needs a position of its own. |
| 4 | P ≥ B | Each original conflict must change. |
| 8 | P + A ≥ M | Each new kind needs at least one changed or added position. |

The warning code adds the numbers of the failed checks. The four buttons under the first expandable panel make one condition at a time fail on the same four original records.

**The smallest total touched is max(B, M)** whenever all locked records are compatible and the mix can be chosen freely. A single position can resolve a conflict and supply a missing kind together. Protecting compatible duplicates can force a different mix while leaving this total unchanged.

Every cheapest mix has exactly that total. Add at least max(0, U − F) positions and leave at least B changes for original records. Every integer split in that range works. If the buyer wants as few changes to old records as possible, the reader chooses the largest number of additions in the range that the budget permits.

### Why those conditions suffice

Keep the protected records. From the other rows reserve one witness for each already present kind without a locked witness. That uses U − M unlocked positions and protects every kind already supplied. Every conflict is outside this reserved set. The remaining positions and new observations have room for the missing kinds exactly when the space check passes. Revisit conflicts first, then use unneeded slots as necessary. The two work limits guarantee that enough changed or new positions are available. Unused capacity can stay unused.

### The missing warning

Code 6 would mean insufficient space and too few rechecks, with safe locks and enough combined capacity. That is impossible. Already supplied kinds without locked witnesses occupy distinct usable slots, so U − M ≤ F − B. If U > F + A and B > P, then M > P + A. At least warning 8 is also due. All fifteen other codes occurred in the [small exhaustive run](results/Execution.txt).

## Carry a file forward

The [sample file](review.tsv) has tab-separated columns **ID**, **Type** and **Locked**. Use a private copy and unique labels. Type 0 means a conflict. Types 1 through k are required. Type k+1 means a compatible extra. Use 1 for a protected position and 0 for an open one. The sheet path records the original file digest.

~~~sh
python3 -B certify.py --tsv review.tsv --types 4 --rechecks 1 --add 1 --compare examples/demo
python3 -B certify.py --matches duplicate.tsv --locks 01011011 --rechecks 1 --add 0 --compare examples/bridge
python3 -B certify.py --case "audit 4 2 0 1,1,2,0 1000" --save new-example
~~~

[Four-record receipt](examples/demo/review.json) · [Proof of the plan](examples/demo/Invoice.lean) · [Rocq counterpart](examples/demo/Invoice.v) · [Projection receipt](examples/bridge/review.json)

**From study 47** starts from the earlier [duplicate file](duplicate.tsv). Project the matching rows to the selected names. Each exact required projection supplies one kind. Every repeated copy keeps its own position. A row touching each proposed line without supplying an exact projection is an extra. A row missing a proposed line is a conflict. The lock string is separate and follows the matching rows in file order.

The two BE copies in that example are locked. CE is missing. The signal is 2 even with enough recheck capacity for one change. Unlocking R5 in the exercise makes room for a possible CE record. The actual evidence would have to justify CE. No input record changes when you toggle a lock.

## Unresolved

Could a buyer test all fifteen attainable warning combinations on one fixed list by changing only the locks and budgets? How small could that list be?
