# One rule short

[Try it offline](index.html) · [Print the Blue example](example.pdf) · [Inspect the mathematics](MAP.md)

A buyer asks for the same review in two offices. One office has accidentally deleted the line **C or E before the broad quote**. The other has lost just **C** on that line. How many decisions does each mistake change?

**Sixty each, in opposite directions.** One office accepts 60 orders that should fail. The other blocks 60 orders that should pass. Ask which orders changed before you accept a count.

## Try the change

Open the [review](index.html) and leave **Blue** selected. A star stands for the quote matching every invoice price. Here a pass means the broad quote alone would survive the original elimination policy. It says nothing about who deserves a contract.

1. **Whole line** admits D → ★ → A → B → C → E. D satisfies three other lines. Nobody from C or E was early.
2. **Move E before ★ and omit only E**. Now D → E → ★ → A → B → C passes the original checklist. The edited line requires C, so the copied checklist refuses it.
3. Try **Only C**. This is the other 60. Switch to **Gold**. It also starts at 348 passes out of 720 but behaves differently under the same edit.
4. Under **Inspect one order**, click any quote except the first to move it one place earlier. Pick a waiting set to jump to a specific failure. The last panel gives a command to check that exact order.

| Make this change alone | Blue | Gold |
| --- | ---: | ---: |
| Omit the entire C or E line | 60 new passes | 24 new passes |
| Lose C, so E is required | 60 new refusals | 36 new refusals |
| Lose E, so C is required | 72 new refusals | 84 new refusals |

Blue’s C or E line and D or E line each have two names and two ways to generate the line. Omitting D or E admits only 24 bad orders. Neither the length of a rule nor the number of ways to write it prices its loss.

## Why just four sets explain sixty orders

Consider [Blue](blue.tsv), checking one item at a time. The first row has matching rivals A, B, E. The next three have C, D then B, C, E then D, E. Each rival reviewed before ★ can be removed because ★ covers everything. If a row runs out of rivals, ★ must stay. Otherwise ★ can go. Only the set of rivals still waiting matters.

The smallest groups hitting all four rows are BD, ACD, CE and DE. Require at least one early member of **each** group. If the office drops CE, exactly the orders failing CE alone slip through.

| Waiting after ★ | How many ways to order the two sides? | Total |
| --- | --- | ---: |
| C E | 3! × 2! | 12 |
| A C E | 2! × 3! | 12 |
| B C E | 2! × 3! | 12 |
| A B C E | 1! × 4! | 24 |

D has to be early. Otherwise DE fails too. A and B are free. The count is 12 + 12 + 12 + 24. A rule with only one name has a particularly sharp failure mode. Removing its last name leaves a demand that nobody can satisfy.

## Recheck the example

In the extracted kit, run these commands with the [listed tools](MAP.md#local-replay). Comparison regenerates proof files from your input and the local kit. It runs those newly generated files. Keep the kit and the original input under your control.

~~~sh
python3 -B certify.py --tsv blue.tsv --cap 1 --rule 3,5 --order 5,1,2,3,4,6 --compare examples/demo
python3 -B certify.py --tsv blue.tsv --cap 1 --rule 3,5 --remove 5 --order 5,6,1,2,3,4 --save my-review
python3 -B certify.py --case "price 5 20 0 19 12 22 24" --order 5,1,2,3,4,6
~~~

[Original example](examples/demo/review.json) · [Lean proof](examples/demo/Invoice.lean) · [Rocq proof](examples/demo/Invoice.v) · [Saved run](results/Save.txt) · [Gold sheet](gold.tsv)

For the **rule**, use increasing rival numbers starting from 1. C and E are 3 and 5. Omit `--remove` to delete the line. For an **order**, count all quotes including ★ at 1. Now C and E are 4 and 6. The generated proof arrays start at zero. The clock gives the place of each quote.

**Your own sheet.** Use a UTF-8 tab-separated file with Line, Invoice, the broad quote and up to five rivals in the same unit. Give distinct labels, up to five item rows, and amounts with up to two decimal places. The broad quote must match each amount. The cap selects all item subsets of that size, clipped to the available items, up to six tests. With zero selected items the one empty selection matches everyone. The sheet path records the exact input digest and cap. The direct path starts with the matching sets. Identical masks can come from different sheets.

The offline page computes in JavaScript and keeps the current sheet in the page. Use the separate replay to check the mathematics. The contact between the price sheet and the masks, the authenticity of labels, completeness of the record and choice of policy still require judgment. An order count is neither a monetary loss nor a forecast.

## Unresolved

A reviewer deletes two rules together. When do their separate prices add exactly? Can three rules pass every pairwise check and still admit a new order together?
