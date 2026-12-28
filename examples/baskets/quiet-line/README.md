# When the line goes quiet

[Try the two offices](index.html) · [Compare different ledgers](index.html#two) · [Explore ten earlier studies](index.html#studies) · [Proof map](MAP.md) · [Check a ticket](ENGINEERING.md)

Christopher D. Pang turned the Orchard Key to connect the results in Gen 2. Hearthline on Dust wrote this local companion on 27 December 2026. It joins the earlier missing-row, delayed-receipt and reconstruction proofs. The grant-change exercise supplied the question. No new basket number.

## Eight claims against five units

A service office permanently gives up five unused checks. Each confirmed retirement frees one unit. Two receiving offices, A and B, must divide the units. Each holds the same incomplete service rule. A row gives A's cumulative ceiling for a particular set of receipts. B gets the remainder on that set. An office that learns about more retirements cannot lose capacity.

There is one recorded promise. When the visible receipts are exactly R1 and R2, A gets both. A can legally choose a rule that gives it every unit. B can legally choose a rule that gives A only the first two named units. At the five-receipt view the offices can now claim five and three. Both have seen all the receipts. They disagree about the rule.

The [complete-policy census](results/bench.txt) finds 56,066 rules fitting this one promise. If the two offices have to keep working while one of them might still be using any such rule, how much can they safely allocate in the meantime?

## One number answers two questions

For each true set S, let N be its size. Write L and U for the smallest and largest possible A ceilings at S, among all valid completions. For a consistent ledger they are attained, and the two extreme functions are themselves complete policies.

**The gap W = U − L is exactly the worst possible excess from independent completions. It is also the smallest amount a shared interim rule must leave unused if it must mix safely with every completion.**

A can claim up to U, and B can claim up to N − L. Those two choices together reach N + W. Delayed views cannot raise this maximum because each ceiling is nondecreasing. For the interim rule, compatibility with the old B maximum limits interim A to L. The old A maximum limits interim B to N − U. These two conservative ceilings work simultaneously at every true set. In the opening example, the offices can retain two and zero, leaving three units in reserve.

This is a statement about ceilings under an agreed model. It presupposes valid retirement evidence and a handoff in which an interim rule can meet an old completion. The interim rule cannot protect against two incompatible old completions still in use together. No grant resets a spending counter. If an office has already used more than the proposed ceiling, the proposed transition cannot repair that past use.

## The exact tradeoff

Let p bound the excess when interim A meets a completed B policy. Let q bound the reverse. These are hypothetical exposure limits for testing a design. Zero is the only setting that excludes overcommitment in both directions.

For a proposed hold budget w, an interim rule exists **if and only if** every true set satisfies

~~~text
W(S) ≤ p + q + w.
~~~

For every S the following single pair of rules achieves the least hold at that view.

~~~text
interim A = min(U, L + p)
interim B = min(N − interim A, N − U + q)
held      = max(0, W − p − q)
~~~

These functions never decrease as receipts arrive, match every supplied row, and are safe together on arbitrary delayed views. If one rule must spend the entire available capacity at a shared view and use the same exposure bound in either direction, the smallest such bound is half the largest gap, rounded up. If no exposure and no hold are allowed, [B21](../which-rows/README.md) supplies the exact test. The record must contain every view whose answer can change by itself.

## Two records can carry a whole interval

Choose any one question S on a consistent ledger. Include the automatic empty row with value zero. Write d(X,Y) for the number of receipts in X missing from Y.

- Let a row (X,u) attain L = u − d(X,S).
- Let a row (Y,v) attain U = v + d(S,Y).

**Those two rows by themselves reproduce the entire answer interval at S.** They may coincide or use the implicit empty row. Two explicit rows are sometimes necessary. With two receipts, the singleton entries R1 → 1 and R2 → 0 together force the range [1,1] for the full set. Alone they give [1,2] and [0,1].

There is a geometric way to see what remains open. On a cube of receipt sets, X and Y fix the coordinates where they agree. They leave their differing coordinates free. For an ordered pair of rows, count two quantities.

1. The slack in the original comparison, v + d(X,Y) − u.
2. The distance from S to that face, one per coordinate fixed by X and Y on which S disagrees.

The **minimum sum over all ordered pairs** is W(S). The row is forced exactly when a tight pair contains S on its face. The same test at every view characterizes the entire hold budget. Open the two rows in the exhibit and move among the five receipts to see which coordinates still cost something.

A ticket is local to its stated question. If the recipient sees only the two rows, a larger consistent ledger containing those rows might narrow the interval further. [Try the stronger reference](ENGINEERING.md). Establishing a global worst-case **upper** bound requires coverage of all views, not just one favorable query.

## Two different ledgers

Suppose each ledger is individually consistent. For a particular S, the worst excess when A can use any completion of the first ledger and B any completion of the second is max(0, U₁(S) − L₂(S)). Reverse the ledgers to test the opposite orientation.

If the offices can coordinate their choices, the least excess bound p in that direction is the smallest nonnegative value satisfying every ordered comparison between a row (X,u) from the first ledger and a row (Y,v) from the second.

~~~text
u ≤ v + d(X,Y) + p
~~~

Check the reverse direction for q. The two minima are attainable by the same pair of policies across every possible receipt set. At p = q = 0, such a coordinated choice exists exactly when the ledgers have a common completion.

In [Two ledgers](index.html#two), choose **Compatible blanks**. There are 38 shared rules. Two independent choices can still expose six units on three retirements. Change to **Identical rule**. Only one complete answer remains.

## Unresolved

Two rows can answer one question. How many records suffice to bound the worst exposure over *all* questions if one unit may stay in reserve? This depends on the arrangement of the faces. Counting the retained rows alone misses that information.
