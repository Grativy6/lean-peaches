# Why a tiny bias can double the bill

[Inspector](index.html) · [Replay map](MAP.md) · [Lean proof](lean/FragilePositions.lean) · [Rocq proof](rocq/FragilePositions.v)

## 1. The record and its observer

The seven base rates are 7 through 1. Each line costs either the base rate (0) or twice that rate (1). The bill is 42, so the extra rates total 14. K is the parity of the answers on lines 3, 5 and 6 and travels with the order. These are the complete legal orders, written with K last.

| Order | Sent | Order | Sent |
| --- | --- | --- | --- |
| A | 00111100 | H | 11000011 |
| B | 01011010 | G | 10100101 |
| C | 01100110 | F | 10011001 |
| D | 01101001 | E | 10010110 |

Two distinct positions change. K can be one of them. The eight legal words are at least four positions apart. The received word is held under a reader that accepts only a clean or single-error explanation. A candidate for the new call must be exactly two changes away. The [earlier contact result](lean/pinned/TheCallback.lean) and [its counterpart](rocq/pinned/TheCallback.v) classify these sets. They have one, two or three candidates.

The clerk chooses one list of line questions from the delivery and gets accurate answers. A list works if it gives different replies for every pair of remaining candidates. Any order of the questions is allowed in the lower bound, even repetitions. The displayed plans always use distinct lines in increasing order.

## 2. Cost and equality

Write D(i,e) for the delivery when order i suffers error pair e. A deterministic plan f returns a list of line numbers, possibly empty. A bystander sees that list. Two lists with the same length but different line numbers are distinct observations.

The score for source i is the sum of all 28 list lengths. For a common nonnegative weight vector w, the weight of observing request s is

    M(i,s) = sum of w(e) over e with f(D(i,e)) = s.

The plan hides the source for this mix if M(i,s) is the same for every i, for each request s. Taking A as reference suffices. The common total weight cancels when converting masses into probabilities. The formal model uses natural number weights, covering rational frequencies after scaling. The zero vector makes the mass identity vacuous and the interface refuses to normalize it.

## 3. A genuinely uneven mix with optimum 36

One possible source needs no call. Two need at least one binary reply. Three need at least two. The previous [balanced plan](lean/pinned/QuietCall.lean) always uses these minima.

For two candidates, look at lines 1, 2 and 4. If just one distinguishes them, ask it. If two do, choose 1 from {1,2}, 2 from {2,4} and 4 from {4,1}. For three candidates use 1 and 2 if they distinguish all three, otherwise 4 and 7. For each original order the six requests have counts 4, 4, 4, 4, 6 and 6 in the order silence, 1, 2, 4, 12 and 47. The total number of line confirmations is 36.

Whenever 7 and 4 flip together the short plan asks for line 4, whichever order was sent. Give that error pair weight 2, with weight 1 elsewhere. The six visible weights are now 4, 4, 4, 5, 6 and 6, again independent of the sender. The unweighted cost remains 36, and the weighted cost is 37/29. Pointwise minimality makes this optimal for this mix on both measures.

By contrast, doubling the weight of 7 and 6 gives silent weight 5 for A and H but only 4 for B through G. The balanced plan fails the frequency test. A failure of this particular plan is insufficient to conclude that 72 is necessary for this specific mix.

## 4. One plan for every mix

The request must be independent of the sender for each fixed error pair. Necessity follows by putting all mass on the chosen pair. Sufficiency follows because any weighted mixture of these equal observations stays equal. The result even holds if we only demand protection for all strictly positive unequal weight vectors, as shown below.

Given two pairs that can produce a common delivery, the clerk cannot choose different requests for that delivery. Hence the fixed-pair rule forces the same request for both pairs. This constraint propagates through chains of overlaps.

Label K by 0. Compute the XOR of the position numbers whose received value is 1, adding bits without a carry. Each clean order gives 0. Two flipped positions a and b leave the value a XOR b. It is nonzero and can be read directly from the damaged word. Thus different values cannot share a delivery.

The checked overlap witnesses connect every pair in a row to that row's first pair in at most two steps. The clerk is forced to treat the four pairs in one row alike. The following order defines indices e = 0 through 27, read left to right, then down.

| XOR | Pairs | Minimum lines | Working request |
| ---: | --- | ---: | --- |
| 1 | 76, 54, 32, 1K | 3 | 124 |
| 2 | 75, 64, 31, 2K | 3 | 124 |
| 3 | 74, 65, 3K, 21 | 2 | 14 |
| 4 | 73, 62, 51, 4K | 3 | 124 |
| 5 | 72, 63, 5K, 41 | 2 | 12 |
| 6 | 71, 6K, 53, 42 | 2 | 12 |
| 7 | 7K, 61, 52, 43 | 3 | 124 |

For example, a delivery of 01101100 could come from A with 64, C with 31 or D with 2K. All give XOR 2. Two questions can settle this particular delivery. A request reused over the entire group requires three.

## 5. Why the prices cannot be lowered

Each group has a short list of counterexamples. A notation such as B/76 means start with B and toggle lines 7 and 6.

| Group | Deliveries sufficient to rule out every cheaper request |
| ---: | --- |
| 1 | B/76, C/76, D/76 |
| 2 | A/75, C/75, D/75 |
| 3 | A/74, A/65 |
| 4 | A/73, B/73, D/73 |
| 5 | A/72, A/63 |
| 6 | A/71, A/6K |
| 7 | A/7K, B/7K, C/7K |

Take group 3. A/74 leaves A and G, which differ on original lines 7, 4 and 3. A/65 leaves A and B, which differ on 6, 5, 2 and 1. No single line works in both cases. Lines 1 and 4 together do. Both proofs check the relevant empty, one-line and two-line lists on the small witness sets and verify the working requests on **all** 224 source events. The standalone computation separately joins overlapping deliveries without using XOR and scans all 128 subsets per component.

Each order faces four groups of four pairs costing three questions and three groups of four pairs costing two. The total is 16 × 3 + 12 × 2 = **72**. The lower bound is per event. It therefore holds for any nonnegative weighting of these costs. Write W for total weight and H for weight in groups 1, 2, 4 and 7. The all-weights optimum is

    2W + H weighted questions, or 2 + H/W per case when W > 0.

That formula prices the universal guarantee. It does not optimize a tailored policy for every separate input distribution. The comparison 72 versus 36 counts each position pair once.

## 6. A single known mix can force the entire rule

Give pair e the positive integer weight

    w(e) = m × 2²⁸ + 2ᵉ,    0 ≤ e < 28.

An observer may know this distribution exactly. For any request, its total weight modulo 2²⁸ records precisely which error pairs produce it. Indeed, the sum of the distinct 2ᵉ terms is smaller than 2²⁸ and represents their subset uniquely. The common offset vanishes in the remainder.

If a request has equal weight for two senders, its subsets must agree. Apply that argument to every request, including silence. The clerk must ask the same thing on each fixed pair across senders. This is the universal constraint again, and 72 is necessary and sufficient even for this one known mix. Integer weights prove the real-distribution implication too, since any rule working for every real distribution must work for these rational examples and the fixed-pair condition suffices for any mixture.

For positive m all weights lie strictly between m × 2²⁸ and (m+1) × 2²⁸. Increasing m makes the relative spread arbitrarily small. At m = 100 the largest weight is less than 1.005 times the smallest. The requirement is exact mathematical equality. It says nothing about the sample size needed to detect a small difference.

## 7. What was left out

A summary bit about two lines is a different kind of question. Earlier work exhibits a fixed two-bit summary that separates the candidates. This study charges individual line confirmations in a single deterministic round. It assumes a reliable source, no other visible data, a known catalogue and a common distribution over exactly two distinct changed positions. Claims under different assumptions require separate evidence.
