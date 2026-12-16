# From routes to a safe selection

[Two reports](README.md) · [Try the six](index.html) · [Map](../MAP.md)

Let every original ID carry a natural number and a finite family of possible routes. A route is a finite set of suppliers needed together. A report survives if **some** route avoids every withdrawn name. No routes means a dead report. One empty route makes a report permanent. All claims below are conditional on the supplied routes.

Hold the list of eligible IDs fixed. Shortening a list selects originals with their existing routes. Rewiring a report describes a different source history.

## Which loss can change a verdict?

For a proposed remainder $r$ modulo $m>0$, collect the routes of all reports contradicting the claim. A loss set silences all those objections exactly when it meets every collected route. Call such a loss a blocker.

1. Every blocker of the full list blocks a sublist.
2. In the other direction test each inclusion-minimal blocker of the sublist of size at most the loss allowance. It must also block the full list. Any larger blocker contains a minimal one, so these tests suffice. Minimal here means that no name can be omitted. Different minimal sets can have different sizes.
3. With one possible loss, keep whether there is any dissenting route at all, then the intersection of the dissenting routes. The intersection names exactly the single suppliers whose loss silences all dissent. With no dissent use the separate presence test. At two losses the intersection alone fails. Two alternatives {A} and {B} have empty intersection, as does one empty route. Losing A and B together distinguishes them.

Include the formal test $m=1,r=1$. Every actual value disagrees with it. That distinguishes an empty list from every nonempty one. [Loss.equality](https://github.com/Grativy6/lean-peaches/blob/8aa79c93d7b80236389bc8ce8b17e5c02201f71c/examples/remainders/Loss.lean#L25-L42) makes the resulting agreement test exact for the whole arithmetic record. [Classes](https://github.com/Grativy6/lean-peaches/blob/8aa79c93d7b80236389bc8ce8b17e5c02201f71c/examples/remainders/Classes.lean) supplies a finite family of equivalent dissent sets by summarizing subsets of the original values.

[Routes.lean](Routes.lean) proves `test`, `frontier` and `one_loss` against those imports. With one singleton route per report, `partition` recovers [Sources.finite_sources](https://github.com/Grativy6/lean-peaches/blob/8aa79c93d7b80236389bc8ce8b17e5c02201f71c/examples/remainders/Sources.lean#L45-L59). The computation need not be cheap. Both the set of arithmetic tests and the family of minimal blockers can grow quickly.

## What the counts recover

Group the reports by value. Write $C(W)$ for the number in one group that can run with precisely the suppliers in $W$ available. Suppose each report has one fixed set of requirements. Let $N(U)$ count those requiring exactly $U$. Then

$$
C(W)=\sum_{U\subseteq W}N(U),\qquad
N(W)=C(W)-\sum_{U\subsetneq W}N(U).
$$

Process sets from smallest to largest. [Census.lean](Census.lean) proves the sum and uniqueness, and relates available sets to losses. The following deductions use this identity and finite counting.

- A negative answer rules out the fixed-route explanation. A single report runnable from A or B gives counts 0, 1, 1, 1. The required joint multiplicity would be −1.
- Conversely, when every coefficient is a nonnegative integer, make that many copies with those exact requirements. This recovers the whole table. The total is $C(\text{all})$. We count reports usable at full supply.
- Under that fixed-route promise, equal full tables by value permit a bijection matching both value and requirements. Such a bijection preserves the size of any optimal selection. The table alone can leave the actual IDs unknown. Extra eligibility, price, travel or access rules would also have to match.

**Can the table certify the promise itself?** Up to permutation and redundant routes, yes exactly when the positive requirement sets within each value form a chain under inclusion. This statement assumes the fixed-route model fits.

For an incomparable pair of requirements $U,V$, replace their two reports by one runnable with either set and another requiring their union. The total in every column is identical. The first report now has two incomparable minimal routes. Conversely, for a chain, start with the smallest requirement $U$. Every positive column contains $U$. All reports seen at $U$ persist in every such column by monotonicity. Their whole behavior is forced. Subtract them and repeat up the chain. This identifies row behavior, which still leaves the origin of a computation open.

## Every price in between

Here is a general pencil argument. Fix a finite set of suppliers, a complete table **by value**, and any family of allowed losses. Assume all reports are eligible and cost one each. Consider all assignments of monotone routes consistent with the table. The smallest safe pack sizes across those assignments form an integer interval.

Take two reports of equal value with live predicates $P,Q$. Replace them by $P\lor Q$ and $P\land Q$. To realize the first, allow the routes of either report. For the second, use all unions of one route from each. In every column the number of surviving reports of that value stays unchanged.

- An old working pack can keep the first new report whenever it used either old report. It may now have an extra surviving value, but every such value occurs in the full column. A selected list already matching the full verdict for every remainder keeps that property when more full-list rows are added.
- A new working pack can be restored to the old list at a cost of at most one extra report. If it takes the first new report, keep both old ones. If it takes only the second, either old report suffices whenever that second one ran. All other rows stay fixed.

Thus the optimum stays put or drops by one. Apply a fixed sorting network of these two-input operations to each value, with live first, for instance repeated adjacent passes. In every column, the first $C(W)$ IDs of that value are live. All assignments with the same table reach the same final pattern up to renaming. A largest optimum exists because there are only finitely many Boolean behaviors. Starting there reaches the common smallest optimum one step at a time. This argument compares possible histories. It gives no license to replace two actual originals with a synthetic one.

With one repeated value, a nonzero table fitting one fixed route per report, and **all** losses allowed, the endpoints are especially simple. Let $r$ be the number of inclusion-minimal available sets with a positive count. Selecting one live report from each such set covers every positive column by monotonicity. In the fixed-route realization no report can cover two distinct minimal sets. The upper endpoint is therefore $r$. The sorted realization needs only its first report. Every size from 1 to $r$ occurs.

[Choices.lean](Choices.lean) and [Assign.lean](Assign.lean) prove the sharper explicit family in [the two-report example](README.md#sixty-three-different-answers-with-six-reports). In that family even a one-loss allowance suffices to force any prescribed nonempty set. The sorting and chain arguments above are handwritten. [check.py](check.py) implements the two-input operation as `compare`.

## Why the six are the first such pair

Restrict to distinct bypass pairs, exactly two per supplier, with one route per report. The simple graph joining the two bypass names on each card has degree two everywhere. Its components are cycles. On a cycle of length $l$, a card covers two vertices so at least $\lceil l/2\rceil$ are needed. Alternate edges and add the last one if necessary. Different cycles cannot share a card. Hence the price in ones is

$$
(\text{number of names}+\text{number of odd cycles})/2.
$$

A simple cycle has at least three vertices, so six is the first order with two possible prices under these restrictions. On $6t$ names, one long ring and $2t$ triangles differ by $t$ reports with the same single-loss counts. The graph argument is by hand. [Cards.lean](Cards.lean) and [Six.lean](Six.lean) connect coverage to the remainder record and check both six-card prices. `hidden` proves the general count-only threshold. If any $q>0$ out of $n$ positions might be the survivors, keeping $n-q+1$ always hits them. Keeping fewer can miss an entire possible surviving set.
