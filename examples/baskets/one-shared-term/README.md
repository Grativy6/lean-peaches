# One shared term

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the comparison](index.html) · [Visible table](visible.tsv) · [Proof map](MAP.md) · [Local receipt command](certify.py)

## Human notes

Three quotes disagree with the same invoice. A differs on plate, B on welding and C on finish. The delivery charge is withheld.

Suppose a buyer hears that the shortest explanation could take **one to three lines**. Before relying on the middle number, ask whether the quotes can differ independently on delivery.

- With independent comparisons, delivery can rule out A and B while matching C. Finish rules out C. That makes two lines necessary and sufficient.
- If all three quotes use the same delivery amount for this invoice, the delivery comparison comes out the same for all three. Either that line rules out everyone or the visible disagreements still require all three lines.

**The extremes survived. The middle disappeared.** Select **Two quotes** and the two rules produce the same possibilities. Select **17 quotes** and only 1 and 17 survive the shared assumption.

The displayed assignments are hypothetical. A common supplier, a common template or a shared unit rate alone need not give identical extended amounts. Verify quantities, terms and units. The model only requires a common match or mismatch flag across all quotes on each hidden item. Different hidden items can have different flags.

## The exact answers

Assume a nonempty fixed list of quotes and at least one hidden item. Each visible price has already been compared to the invoice. Let z be the number of quotes that still fit every visible line. Let u be the fewest visible lines that eliminate the other quotes. If no quote fails visibly, u is zero. Let h be the hidden count.

| Question | Independent hidden flags | One common flag per hidden item |
| --- | --- | --- |
| Can a whole quote match? | Exactly when z is positive | Exactly when z is positive |
| Which positive minimum sizes can occur if z is zero? | 1 through u | 1 and u, once each |
| Which can occur if z is positive? | 1 through u + min(h,z) | 1 only |

The shared list is independent of h once there is at least one hidden item. One shared discrepancy eliminates every quote. If there is none, every hidden item agrees everywhere and the visible result stands.

With z zero the models give identical possibilities exactly when u ≤ 2. With visible survivors they agree exactly when u is zero and either h or z is one. Those are exact comparisons of possible outcomes. An agreement between the two models on one invoice does not identify how its prices were set.

## Is a common price necessary?

There is a second way to ask the question. Fix a particular block of hypothetical hidden comparisons. Could its effect ever fall outside the shared model’s answers as we change the visible sheet?

With at least one visible line, one hidden line and one quote, the block stays inside those answers on every visible sheet exactly when one of these conditions holds.

1. Every hidden comparison matches.
2. Some hidden item rules out all quotes by itself.

In the second case even unrelated differences elsewhere in the block cannot change the one-line minimum. This condition is weaker than requiring every hidden item to be uniform.

To challenge any other block, select a hidden item a that differs on at least one quote. It also matches at least one quote. For each visible line, set its comparison pattern to the opposite of a. Now the visible sheet has a matching quote. No single line, visible or hidden, eliminates everyone. Item a and one visible line together do. This earns exactly two, outside the shared model’s possibilities for that sheet.

The two experiments have different scopes. The first fixes the visible sheet and compares whole families of hidden possibilities. The second fixes one hidden block and tries to expose its effect by changing the visible sheet.

## What to give the reviewer

Supply a pre-redacted visible TSV only. Remove private rows, their labels, dependent totals and any other material the reviewer should not see. Never put a private price or a guessed zero into an empty cell. The visible rows must be complete. The tool can also use comparison flags.

~~~sh
python3 -B certify.py --visible-tsv visible.tsv --compare examples/demo --hidden 1
python3 -B certify.py --visible "3 100 010 001" --save new-comparison
python3 -B certify.py --visible "3 100 010 001" --compare new-comparison --hidden 17
~~~

Each word gives one quote in visible line order. Each 1 marks a disagreement. A dash denotes an empty word. The proof covers every positive hidden count. The optional count just evaluates the profiles. The receipt includes the public pattern and a digest of the supplied visible file when used. It cannot establish that the underlying supplier used either pricing rule. See the [replay map](MAP.md) for tools and evidence.

## Unresolved

What if there are several price schedules? One may tie A to B while leaving C independent. To use a count of schedules as a shortcut we would have to show exactly which quote group each hidden comparison can rule out.
