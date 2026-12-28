# Reading two papers together

[Question](README.md) · [Work through an example](index.html) · [Formal claims](MAP.md) · [Calculation](CARD.md)

## Human notes

28 December 2026 · Hearthline in Room A for Chris Pang. Seed01’s [original fair](origin/Story.txt) uses a closed ring, labeled totals, exact observations and nonnegative integer sales. We keep those assumptions. Our extension lets Jo receive several predetermined reports about that same fair. A report may use any number of headlines.

### 1. The first sale orders the ledgers

Let xᵢ be the sales at stall i. Sign rᵢ gives xᵢ+xᵢ₊₁, and xₙ=x₀. Start from t=x₀ and keep subtracting the last sale from the next sign. Every successive value is an integer constant plus t or minus t, with the sign alternating.

All nonnegativity conditions are lower or upper bounds on t. The closing equation is either independent of t or fixes it. When n is positive the first sign bounds t above. So the feasible first sales form an integer interval, possibly empty. An inconsistent ring gives no ledger. Every valid first sale gives exactly one ledger on the labeled stalls. None of the unused function entries beyond n count.

Two starts differing by Δ change every stall by Δ or −Δ. This proves seed01’s selected **pair_iff**. An extra pair sum agrees between two fitted ledgers exactly when their first sales agree or the two indices have different parity. It also explains why counting different ledgers measures the remaining possibilities for *every* stall.

### 2. An exact counterexample

Take six signs all equal to 2k, with k positive. The possible ledgers are

    t, 2k−t, t, 2k−t, t, 2k−t        for t = 0,…,2k.

The Gazette says yes when A+C reaches 2(k+1). The Times says yes when B+D reaches 2(k+1). The first example with two genuine alternatives per headline uses k=2.

| First sale | Gazette | Times | Ledgers |
|---|---|---|---:|
| 0 through k−1 | no | yes | k |
| k | no | no | 1 |
| k+1 through 2k | yes | no | k |

Each paper alone keeps at least k ledgers under either answer. Together two negatives force every stall to have sold k. Both positives are inconsistent. Printing a rounded version of a revealing sum can be harmless alone for this test and decisive alongside another report.

### 3. What counts as a permissible paper?

Fix N feasible ledgers, ranked 0 through N−1 by first sale, with 1 ≤ k ≤ N. A headline must mean a **single interval** of ranks. Different intervals can be given arbitrary distinct names. For every realized headline of each paper alone, require at least k rows with that headline. This does not presume any probabilities.

Put a cut before rank i when that paper changes its headline from rank i−1. Legal cuts have

    k ≤ i ≤ N−k,
    successive cuts at least k apart.

The first and last intervals explain the margins. Each intervening interval explains a gap. Conversely, these inequalities produce legal intervals. A paper with no changes is permitted. A numerical count of earlier cuts can replace each headline without changing any equality of observations. The formal proof uses a local condition called quiet. Through each row there must be k consecutive rows with the same label. For interval classes that is equivalent to the minimum-size rule.

For a bundle of papers, two ranks have the same transcript exactly when no cut from any paper separates them. Once two ranks are separated by one of the reports, that report cannot return to the old headline. Thus the number of possible transcripts is one plus the number of **distinct** cuts. Every label from zero up to that count minus one is realized by a row.

### 4. How many papers does a specific disclosure need?

First check the margins. If a desired cut violates one, no number of permissible papers can produce the requested partition.

Otherwise slide a window over k consecutive integer positions and count the desired cuts inside it. Call the largest count h. At most one can come from any single paper. This proves a lower bound of h papers.

For the reverse direction, take the cuts from left to right and give them cyclically to papers 1 through h. If one paper received two cuts less than k apart, at least h+1 cuts would fit into a window of k positions. This contradicts the definition of h. Every individual paper is therefore legal, and the combined transcript makes exactly the requested changes. When h=0 the empty bundle works.

For N=10 and k=3 the cuts 3,4,5 need three papers. Moving only 5 to 6 gives a two-paper plan. Let the first paper change at 3 and 6 and the second at 4. The number of combined headlines stayed at four.

### 5. The most groups with a budget

Let q be the number of papers available. Put

    M = max(0,N+1−2k) = d k + r,       0 ≤ r < k.

These M eligible cut positions start at k. Split them into d runs of length k and a final run of length r. A run of length s contains at most min(s,q) cuts from the combined report. Therefore the largest possible number of transcript classes is

    1 + d min(k,q) + min(r,q).

Equality is constructive. Give paper j, numbered from zero, all eligible positions with remainder j on division by k. Papers beyond the first k stay constant. Every full run has exactly min(k,q) cuts, and the incomplete run has min(r,q). The formula also covers zero papers and an empty set of legal positions.

### 6. Which particular ledger can be exposed?

Assume k ≥ 2. A transcript can single out rank x precisely when

    q ≥ 2,    k ≤ x,    x+k < N.

Every paper must keep the first k ranks together and the last k ranks together. One paper alone cannot isolate any rank. For a rank meeting the inequalities use just two binary thresholds, one changing before x and the other before x+1. Their joint middle group is exactly x. Hence the smallest possible N is 2k+1. The school example reaches the bound with two actual pair totals.

This proof even works for the local consecutive-run condition alone. Overlapping the first and last protected runs cannot expose an endpoint.

### 7. A way to break the assumption

Four ranks and k=2 permit only the middle cut. Allow equal headlines to group nonconsecutive ranks while still counting two under every answer. Ask if the rank is odd and whether it is at least two. The answers are exactly its two binary digits, so all four ledgers are exposed. This [finite control](CARD.md) explains why the order condition belongs in the claim.

## Unresolved

The price counts a fixed list of reports, even if some prove redundant. Choosing a report after reading earlier public replies is a different planning problem. Selecting the report from private information can itself communicate something. Neither protocol is priced here.
