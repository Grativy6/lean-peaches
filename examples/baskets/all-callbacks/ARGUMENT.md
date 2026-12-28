# Why the invoice is complete

[Return to the reader](index.html) · [Proof inventory](MAP.md)

## 1. The missing direction of the recurrence

The previous paired proof characterizes a tie by integers c,d ≥ 2 and n ≥ 1 satisfying

    2c² = d(d+1)
    H = 2n c²
    J = H − 2n.

The two possible scales are n and 2n. The first nontrivial overlap is (6,8). A forward step is

    c′ = 3c + 2d + 1
    d′ = 4c + 3d + 1.

Growing an infinite family still leaves open the possibility of skipped solutions. For any nontrivial solution, take

    u = 3c − (2d + 1)
    v = 3d + 1 − 4c.

The identity (2d+1)²=8c²+1 gives 2d+1<3c and 3(2d+1)>8c. Thus u is positive and v is nonnegative. Also c≤d, so u<c. The forward formulas applied to (u,v) give exactly (c,d). Expanding the two products then gives 2u²=v(v+1). If u=1 then v=1 and the current solution is (6,8). Otherwise both u and v are at least two and we may descend again. Induction on c proves the list omits no solutions. Strict increase rules out a repeated generation.

## 2. Issue one line per tied report

Number the roots from zero, starting at (6,8). Set Pᵢ=2cᵢ². At height cap B, group i contributes

    Lᵢ = floor(B/Pᵢ)
    reports (nPᵢ, nPᵢ−2n) for n = Lᵢ, …, 1.

The gap determines n. With n fixed and positive, the first height determines Pᵢ. Strict increase determines i. Every listed report is eligible and every eligible report appears once. After taking groups 0 through k−1, the list is complete **if and only if** Pₖ>B. If the omitted period were still affordable, the report of weight one from that group would be missing. Equality at the cap matters.

The printed order puts the newest group first. There are K=Σ Lᵢ callbacks. The sum of the lower charges is W=Σ Lᵢ(Lᵢ+1)/2. The proof defines each triangular number by addition, then proves its product formula. Empty lists are allowed. The count depends on distinct reports, with no assumed frequency of arrival.

## 3. Every bill between the endpoints is possible

Fix the ordered weights. A lower reply contributes the weight and a higher reply contributes twice the weight. The proof starts from the earlier predicate that an actual eligible office can realize a scale. It proves these are precisely the two feasible choices for each line.

Suppose the remaining lines have base total S and attain every integer from S through 2S. Prepending weight w gives two intervals

    [S+w, 2S+w]      [S+2w, 2S+2w].

They overlap or touch in integer steps whenever w≤S+1. Within a group, the remaining smaller weights already sum to w(w−1)/2, which is at least w−1. Other groups can only add to this sum. Induction therefore gives exactly the interval [W,2W], including the zero-line case.

The reader uses a more compact constructive witness. Within each group take the longest descending prefix of weights whose sum does not exceed the desired extra amount. Any remainder is smaller than the next weight and can be picked up as a single additional line. This concrete algorithm is tested against actual totals. The general proof of the interval does not rely on the algorithm.

## 4. Collection and communication have different costs

There are exactly 2^K binary reply vectors. The formal list has no duplicate entries. The filter for total x keeps exactly the vectors that produce x. Thus a fixed label for every history needs K bits, and K suffice.

For the total, subtract W and send the difference. This is an integer from 0 through W. A decoder adds W. Conversely, encoding fewer than W+1 states would identify two distinct attainable totals. The paired capacity theorem proves that b bits suffice exactly when 2^b ≥ W+1.

An agent limited to individual queries still needs every answer. Given any prefix and suffix of replies, the two choices for the intervening line differ in price by its positive weight. A skipped query leaves both completions. This rules out an exact shortcut through those individual answers. A service with all the replies can instead send the aggregate code. This assumes independent choices and no additional observations.

## 5. Seven lines and 42

At B=512, L₀=7 and the next period 2450 already exceeds the cap. K=7 and W=28. The possible extras run from 0 through 28, so 42 costs the buyer the code 01110 (14). FortyTwoLaw counts the complete filtered list at 42 in both proof assistants. The eight histories in display order are

~~~text
0011110   0101101   0110011   0110100
1001011   1001100   1010010   1100001
~~~

Complementing all bits exchanges the two prices on every line. Two complementary invoices sum to 3W. At 42 they therefore pair inside a single total. Each reply is a yes in four histories and a no in four. This last symmetry is a hand observation with an exhaustive check. A probability statement would need a distribution over the histories.
