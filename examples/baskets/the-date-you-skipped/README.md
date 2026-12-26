# The date you skipped

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the grid](index.html) · [Proof map](MAP.md) · [Paired laws](common/Exceptions.terms) · [Make a receipt](certify.py)

## Human notes

A reviewer keeps asking whether a different receipt could explain the same shipment log. Each time one date is hidden, the answer is yes. Every time, the reviewer even hears the same name.

**Does a single history for that receipt fit the whole record?**

It can fail. In our 17-date example, all 131,071 incomplete views have a rival. The complete view has none. The smallest possible collection of rival histories that can do this is **17**. They all describe receipt 2.

## Try it

The reference at receipt 1 always omits the pair 1+2. Receipt 2 can omit 1+2 too. The sender’s admitted histories for receipt 2 each require exactly one exception, a date when the omitted pair is 2+3 instead.

1. Open the five-date grid. With date 1 hidden, R1 fits. The reviewer can say “receipt 2.”
2. Click **Skip next**. R2 fits. The reviewer can still say “receipt 2.” The underlying history changed.
3. Click **Reveal all**. Every rival has a visible disagreement.
4. Enable **Admit one always-matching rival**. This new history resolves the problem across the entire record. An approval to use it must come from someone who knows the real rules.

You can also remove a row. Hide only the corresponding date. A view that used to have an explanation has lost it. The reader answers against the supplied list. It cannot establish that the list is complete.

## The exact price

Take t ≥ 2 dates, n ≥ 3 receipts and one fixed reference run. Each indexed record is a pair of a possible exceptional receipt and a complete history of directions. Each date's missing label is the unordered pair containing the exception and the neighbor selected by the turn. A rival uses a different index and agrees on every visible label.

**A list of m slots can witness all incomplete views without any full-view rival exactly when m ≥ t.** This is an existence statement over possible sender rules. It does not claim every list with that much capacity works.

Why? If one rival works with A hidden and the same rival also works with B hidden, with A and B distinct, every date is visible in at least one of the two tests. The rival works on the union, contradicting full failure. The t tests hiding one date each therefore need t distinct histories. The grid attains this minimum. Every smaller view hides at least one date, so a rival for that single omission also works on the smaller view.

That argument counts whole histories. It never requires t different receipt names.

## A stronger result from three dates onward

In this ring model, even the shape of the example is forced. Suppose **every** proper subset of one reference log has a rival and the complete record has none.

- From t ≥ 3 onward any two dates can be observed while leaving another date out. Two different turns in the reference would reveal its identity immediately. The reference must therefore turn the same way throughout.
- The opposite endpoint of the repeated pair is the only candidate whenever a date is visible. A perfect reverse history cannot be admitted, or it would explain the full record.
- For every date, the candidate must be allowed a history that reverses the reference turn everywhere else and disagrees on exactly that date. The hidden turn has only two possible values.

These conditions are also sufficient. The claim concerns the first t dates. Other histories can exist, and future turns may differ. With **two** dates, alternating the reference turns gives a real exception. Each one-date review has a different possible neighbor. Lean and Rocq check that boundary separately.

For the displayed diagonal grid, if r of the t single-defect rows remain and no permanent match is admitted, exactly 2ᵗ − 2^(t−r) views have a rival. A visible set fails precisely when it contains all r defect dates. A permanent match changes the situation. Every view then has a rival, including the complete one.

## How two results fit together

The earlier calendar theorem applies when the review tests every admitted history, including the explanations it offers for a rival. Our example passes on the **one** chosen record. Test the first rival itself on dates 1 and 2. It has changed direction, so it cannot pass. This is where the calendar would catch the problem.

A useful question for the person presenting a review is “Can you show me the same complete explanation in all these checks?” If the answer changes, keep the different explanations visible.

## Unresolved

How much can an actual reviewer establish when access is capped at fewer than t−1 dates per review? A count of tests alone leaves open how much the tested views overlap.
