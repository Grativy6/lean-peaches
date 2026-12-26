# One of these first

[Try the review](index.html) · [Proof map](MAP.md) · [Two-rule receipt](examples/demo/review.json) · [Visible sheet](visible.tsv)

## Human notes

A buyer has five quotes and a short list of two. **Could this order of review have produced that list?** This local example checks how the list could have been made. A dated record of what the buyer actually did would answer a different question.

Christopher D. Pang and Hearthline · Branchline workshop · 26 December 2026. Fictional prices. Work on a copy containing only the items, comparisons and labels you mean to disclose.

## Try a change in each direction

The rule for the desk is to try removing every quote once. Remove it if the remaining quotes still cover every selection of items that had a match before. A match needs one quote agreeing with the invoice on the entire selection. The buyer sets the maximum number of items in a selection. Include the empty test, which succeeds whenever any quote remains.

Start at one item. The intended survivors are C and D. C alone can match finish. D needs a turn at which either no rival for cut remains or no rival for plate remains.

| D can rely on | Rivals that have to be gone |
| --- | --- |
| Cut | B |
| Plate | A and E |

Can we give the reviewer a checklist? No one quote has to precede D in every working order. If we only ask for compulsory pairs, all 120 orders pass and 50 of those change the result. Ask these two questions instead. Both answers must be yes.

1. Did **A or B** go before D?
2. Did **B or E** go before D?

Either B already went, or both A and E already went. This is exactly the choice between cut and plate. All 70 working orders pass and every other order fails.

- **Erase the first rule.** E D A B C gets through the second rule. D still faces competition on both items and is removed. The actual survivors are A, B and C. Ten bad orders get through.
- **Restore, then erase A from the first rule.** Now B must go before D. The good order A E D B C gets refused even though D can rely on plate. Ten good orders are lost.
- **Erase B instead.** A must go before D. Twenty good orders are lost. The number of damaged decisions depends on which name went missing.

Choose **Single names** to see a short list that only needs individual requirements. Choose **Three names** to see a larger group. **Two items** lets the buyer check plate and delivery together. Only E matches both. The proposed C and D ending is then impossible, so we stop before inferring any timing rules.

## How each name earns a place

Fix an attainable short list and a survivor. Write down every permitted test it alone matches among the survivors. For each such test, record which omitted quotes also matched it originally. These are its rivals.

A group of omitted quotes must send at least one member before this survivor **exactly when the group intersects every rival set**. If it misses one set, try all omitted quotes outside the group first. The survivor now has that free test. Try it, then the group and then the other survivors. This order works and nobody in the group went before the survivor.

Keep only inclusion-minimal groups. With a minimal group, the same order fails its rule and satisfies every other distinct compulsory rule. This witnesses the cost of removing an entire rule. Leave one name off instead and the smaller group misses some test. Its working order witnesses the cost of strengthening a rule by deleting a name.

Each indispensable member has a private test, meaning it is the only member of this group matching that test. Other quotes outside the group may match too.

## The sharp bound

Width counts the names on the “at least one” side of a rule. We ask for the least width that lets a conjunction of these rules characterize all working orders. It is the size of the largest minimal group, or zero if no rule is needed. This measures one particular checklist language. A reviewer is free to use other representations.

With **t** items and cap **k**, the largest necessary width over all tables is

**choose(t, min(t, k)).**

Extend each private test to a full selection of min(t, k) items. Keep the items on which the survivor agrees with the bill. The trimmed test still contains the old test. Among the rivals in the group, only the original member could match it. Minimality requires a match because this remains a sole-match test in the final list. Two members therefore cannot use the same full selection.

For equality, keep one broad quote matching everything. Add one specialist matching exactly each full selection. The broad quote requires at least one specialist to go first, and any single specialist will do. With 17 items checked two at a time, the short list has one survivor and the rule needs **136 names**. Try the last panel. Even at cap zero there is one full selection, the empty one.

## Carry the result

Run from this folder with the tools in [the map](MAP.md).

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --keep 3,4 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 1 --keep 3,4 --save my-review
python3 -B certify.py --case "groups 4 1 3,4 0111 1011 1100 0011 0110"
~~~

The first command compares a regenerated handoff with the sample. The second writes to a new directory. The third starts from comparison flags alone. Each 1 means a different price. These two input routes produce the same proof statements, but only the sheet route binds its exact input bytes. A recipient should use an independently obtained sheet and scope. A changed label can leave every arithmetic result alone.

The browser uses its own small calculation. The separately run checks prove the requirements, counterorders, private tests and width for the encoded input. The counts of actual schedules here come from finite enumeration. No test here checks completeness of a supplier’s records or decides who should win a contract.

## Unresolved

Can duplicating each specialist turn one indispensable rule into more rules than we could ever print? Can a buyer still check one order or challenge one missing rule directly?
