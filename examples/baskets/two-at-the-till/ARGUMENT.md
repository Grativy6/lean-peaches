# The exact margins

[Inspect the four cells](index.html) · [Proof index](MAP.md)

## Model

Write T(k)=k(k+1)/2. The base weights are the consecutive integers k through one, one of each. A yes pays the weight and a no pays twice the weight. Before the total arrives every assignment is allowed. This is the single-group case of the callback invoice. Other groups and repeated prices require their own checks.

A bill t has excess x=t−T(k). It is valid exactly when 0≤x≤T(k). The lines that said no form a subset summing to x. The buyer’s view leaves a reply open when **each answer occurs in some complete history**. Keeping a pair open means every one of the four assignments occurs in at least one such history. The histories need not be distinct across different questions.

The formal development counts positions from the end of a descending vector. This lets line a have price a. The sentinel zero disables a named position in the single-line proof and cannot denote an actual line.

## The bridge to histories

With rates a and b fixed, subtract the extra amount contributed by their no replies. The remaining target must be nonnegative. The remaining lines either contribute their weight or contribute zero. Recursively remove the highest line. If it is a fixed position, skip it. Otherwise the two choices are to keep the target or to pay the highest remaining rate and reduce the target.

RepliesLaw proves equivalence to the existence of a full binary reply vector in the earlier invoice model. This includes the empty prefix and a target below the required deposit. It ensures the natural-number subtraction used in code cannot turn an underpayment into a zero-cost success.

## One line

The largest rate k must sometimes say no, requiring x≥k. It must also be able to say yes, requiring x≤T(k−1). For k≥5, these conditions suffice.

Remove any one rate a. The remaining subset sums cover the entire interval

    k−a ≤ y ≤ T(k−1).

At k=5 the two proof systems check all five deletions. For the induction step, if the new largest rate is removed, the remaining weights are consecutive. Otherwise, starting from k lines, the two ranges with and without the new rate k+1 overlap or touch because

    k+1 + (k−a) ≤ T(k−1)+1.

This holds for k≥5 and a≥1. The resulting union covers the required next interval. Both targets x and x−a fit.

For k=1 or 2 the lower and upper requirements conflict. At k=3 only the center survives. At k=4 the margins allow x=4,5,6. At x=4, prescribing a no at rate two leaves two to form from 1,3,4, which is impossible. At x=6, prescribing a yes there leaves six, also impossible. Direct witnesses settle x=5.

## Every pair

For k≥2 the exact condition is

    2k−1 ≤ x ≤ T(k−2).

Two no replies at the largest rates require at least 2k−1 of excess. Two yes replies there leave only T(k−2) available. The interval is nonempty for the first time at k=7.

For sufficiency remove any 1≤a<b≤k. The remaining weights can form every integer in

    2k−1−(a+b) ≤ y ≤ T(k−2).

At seven and eight lines, the paired proofs directly evaluate the 21 and 28 possible deletions. To extend from k to k+1 for k≥8, first consider b=k+1. This is exactly the single-deletion statement on the first k rates. Otherwise both removed positions are old ones. Adjoining k+1 adds a translated copy of the preceding interval. The two intervals overlap or touch since

    (k+1) + 2k−1−a−b ≤ 3k−3 ≤ T(k−2)+1.

Their union contains the required interval. Subtracting any of 0, a, b or a+b from x therefore gives an attainable residual. RepliesLaw restores the specified replies.

In bill units both requirements have a simple reading. Measure the distance to each endpoint T(k) and 2T(k). For one line require at least k on both sides, subject to the four-line exception. For pairs require at least 2k−1 on both sides. The tests assume k≥2 for comparing both properties.

## Back to 42

At k=7, x=14, the pair bound holds. The proof explicitly identifies this set of histories with the earlier 512-cap bill of 42. Restricting to two yes replies at rates six and seven yields the singleton [0011110]. This proves that the public-total test and the after-sharing disclosure are compatible.

The four-cell count is 1,3,3,1. This is an equality of counts, with no probability model. FullExposureLaw and BothKnownLaw state the exact history for the two-yes box. The separate input certificates check the corresponding lists and masks for individual pairs and bills.
