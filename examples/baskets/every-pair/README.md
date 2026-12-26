# Every pair passed

[Try the review](index.html) · [Fictional price sheet](visible.tsv) · [Receipt for the supplied order](examples/demo/review.json) · [Proof map](MAP.md)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. A buyer inherits the original quotes, a proposed final list and every before-and-after rule that holds in all valid reviews. Does passing all those rules guarantee the order works?

## Fifty false passes

Try removing each quote once. Keep it if taking it out would lose the last match on any allowed selection of items. A single quote must match all items in the selection. With the review limit set to one, start with the five quotes below.

| Quote | Items matching the invoice | Proposed result |
| --- | --- | --- |
| A | Plate | Omit |
| B | Cut | Omit |
| C | Finish and delivery | Keep |
| D | Plate and cut | Keep |
| E | Plate and delivery | Omit |

C can stay at any time because only C matches finish. D has a choice.

- If B has already gone, D alone matches cut.
- If A and E have both gone, D alone matches plate.

No single quote must be gone before D. No other pair is compulsory either. The pair checklist accepts all 120 orders. Only **70** give the requested ending.

In the [viewer](index.html), try **After Quote B** and **After Quote A and Quote E**. Each gives a legal schedule. Then try **Pass pairs, fail review**. You can swap two positions by selecting them in turn.

The supplied order A, C, D, B, E passes every compulsory pair. At D’s turn, B still matches cut and E still matches plate. D goes. The actual survivors are B, C, E. The two proof languages certify both verdicts on that particular order. The 70 and 120 are counts from replaying the finite example.

### Two ways to read the same rule

A reviewer can write **B or (A and E)** before D. The following two checks express exactly the same choice. Both must pass.

1. Before D, at least one of A or B has gone.
2. Before D, at least one of B or E has gone.

If B has gone, both checks pass. If B remains, the first requires A and the second requires E. Imposing any of those three predecessors individually would reject a valid schedule.

## How to check a new sheet

1. Check that the ending can occur. Every original yes needs a final match. Every survivor needs an allowed test for which it is the only final match. If either fails, report an impossible ending. Do not draw a graph of supposed historical facts from it.
2. For each survivor, find its possible tests. Write down the **rivals** for each one, meaning the omitted quotes that also match that test. To keep a survivor, all rivals of at least one test must already have gone. Discard a set of rivals if another set is contained in it.
3. A quote must precede the survivor exactly when it appears in every rival set for that survivor. To challenge one proposed pair, leave this possible predecessor alongside the final quotes. Can the survivor still earn a reason? If it can, the procedure constructs an order with the pair reversed.
4. Test the survivor immediately after just the compulsory rows. If this works for every survivor, the pair list is exact. Otherwise put one failing survivor at this earliest point, followed by the other omissions and then the other survivors. All required pairs pass. The full review fails.

In other words, every survivor must have a reason whose set of rivals equals the intersection of all its rival sets. This is necessary and sufficient.

## How small can the trap be?

For an item count t, review cap k and m quotes, pairwise requirements suffice **for every reachable ending on every such table** exactly when

**k = 0, or t ≤ k, or m ≤ k + 1.**

If the cap is positive and the sheet has more items than the cap, the first possible failure has **k + 2 quotes**.

Why the bound works. Focus on one survivor. Each competitor still present after the compulsory predecessors can be separated from it on some item. Otherwise that competitor would itself be compulsory, or the target could never work. Choose one such item per competitor. At most m−1 items suffice, and the set uses at most t distinct items. The zero cap is separate because only an empty test is allowed.

Why it cannot improve. Let a broad quote match everything. Give it k+1 rivals, each missing one different item. Try to keep just the broad quote. No single rival has to go first, because once any one is gone the other k can be ruled out by k items. With every rival present, no k-item test can rule them all out. More quotes can repeat the last rival. With repetitions, a single omission may cease to suffice, but every individual rival can still be left until after the broad quote by first removing all the others.

The **Smallest case** is A matching both items with two rivals matching one item each. At cap one, all six orders pass the pair checks and four work. Raise the cap to two and all six work.

## Carry the record

Use the [local tools](MAP.md). Compare the saved handoff against independently chosen inputs, then change only the order.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --keep 3,4 --order 1,3,4,2,5 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 1 --keep 3,4 --order 1,5,4,2,3 --save working-order
~~~

Check the order verdict separately from the general pair verdict. A particular schedule can work while the checklist has gaps elsewhere. A verified objection is a successful proof replay. A failed replay establishes neither answer. Any claim about the order people actually followed still requires its own record.

## Unresolved

If the reviewer can ask that at least one member of a named group go first, which groups are required? How large can an indispensable group get?
