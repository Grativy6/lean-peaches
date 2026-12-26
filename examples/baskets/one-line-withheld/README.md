# One line withheld

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the visible sheet](index.html) · [Example TSV](visible.tsv) · [Proof map](MAP.md) · [Local receipt command](certify.py)

## Human notes

An office may share the invoice and quotes except for one line. Can a reviewer establish that none of the quotes matches the entire invoice? How much could the answer depend on the withheld line?

**If every quote already has a visible mismatch, the reviewer can settle the question.** The visible conflict remains valid whatever is on the private line. If a quote matches all the visible amounts, a complete match and a conflict are both possible under the assumptions below.

The checker does not ask for the private item. Prepare a copy containing only the rows the reviewer may see. Omit private names, amounts and dependent totals before opening that copy. Do not infer a private price from this demonstration.

## Try the same three lines twice

The visible rows are plate, welding and finish. The invoice agrees with all but one of those rows in each of quotes A, B and C. Their disagreements occur on three different rows. Quote D agrees on all three.

- **With D**, a whole match remains possible. If D differs on the private line and all others match on that line, all four lines are needed to eliminate all four quotes. If all four differ on the private line, that line alone suffices. The intermediate costs 2 and 3 also occur.
- **Without D**, all three quotes already fail. All three visible rows are needed to demonstrate the conflict with permitted evidence. In a completed sheet the smallest conflict could still be 1, 2 or 3.
- **17 lines** gives the largest jump in the viewer. A single withheld item may eliminate all 16 quotes. The public sheet can require 16 separate items to reach the same conclusion.

The two quote lists in the first examples are deliberately different. The buttons under **Possible full outcomes** keep the chosen visible table fixed. They change only the hypothetical comparison flags on the private line. The selected story is never added to the visible evidence.

## What the mathematics says

There are t aligned items including the withheld one, m named candidate quotes and one fixed invoice. The cost is the fewest items needed to show that each quote disagrees at least once. A full match is a separate outcome. With m positive, no zero-item review establishes a conflict.

The hidden comparison with each quote is free to be either a match or a mismatch. This is a statement about which completions the evidence permits. A known total, an agreed formula, a price dependency, additional fields or public timing information may restrict the completions. In that case the interval below may be wider than what the parties actually permit.

### Every fixed visible sheet has an exact interval

Construct a completion by marking a hidden disagreement for exactly the quotes that agree everywhere visible. The construction eliminates every quote. Let U be the shortest conflict in this completion.

Any other conflicting completion must keep all of those disagreements. Adding disagreements cannot increase the required number of lines. So U is an upper bound. At the other end, making every quote differ on the hidden item gives cost one.

Now change the hidden flags to disagreements **one quote at a time**. A step can reduce the minimum by at most one. Any new shorter explanation works on the previous sheet after adding one line where the changed quote used to disagree. No other quote changed. Moving from U down to one therefore realizes every integer in between.

This proves exactly which minimum sizes can occur while the visible evidence stays fixed. A full match is possible as well exactly when some quote matches every visible line. The alternatives carry no probabilities.

### How much does one refusal cost?

If the visible sheet still conflicts, U is exactly the visible minimum. Write r for the original minimum before redaction and s for the visible minimum afterward. With m positive the complete set of attainable pairs, over all such sheets with t total items, is

**1 ≤ r ≤ s ≤ m and s < t.**

The upper bound comes from one mismatch per quote and the t−1 available lines. For sharpness, let each of the first s quotes fail on its own different visible item. Duplicate the final comparison pattern if needed for more quotes. This visible part needs s items. The interval argument supplies all the possible positive original minima through s.

There is a different failure mode. If the original sheet had a conflict, withholding a line destroys every available conflict exactly when at least one quote differed **only on that line**. In that case the remaining evidence cannot settle whether the whole quote matched. It does not establish that the quote was accepted, approved or owed.

## Make a receipt

The browser previews the result without uploading data. Use the [full local tools](MAP.md) to check a supplied sheet or just a set of flags.

~~~sh
python3 -B certify.py --visible-tsv visible.tsv --compare examples/demo
python3 -B certify.py --visible "3 100 010 001" --save review
python3 -B certify.py --visible "3 100 010 001" --compare review
~~~

Each word is a quote in visible line order. Each 1 marks a mismatch. Leave the hidden line entirely out of the request. With no visible lines use one dash per quote. The sample input **0 - -** allows a complete match or a one-line conflict.

The visible TSV has headers **Line**, **Invoice**, then one name per quote. Use a single currency, consistent units and complete amounts in exact hundredths. A blank amount in an otherwise visible row is rejected. The file digest covers the supplied visible source bytes only. The comparison grid, list size and derived results can still disclose information. The person preparing a copy must decide what may travel.

## Unresolved

What if a second line is withheld? When the visible sheet still rules out every quote, one hidden line already realizes every possible positive cost. The case where some quotes survive the public view has more room to change.
