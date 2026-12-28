# Reading a clock with missing links

[Puzzle](README.md) · [Formal map](MAP.md) · [Finite evidence](CARD.md)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang. There are n events of each kind, numbered separately from zero. Events within each type retain their order. A matching f sends each penalty i to a unique explanation f(i). Every explanation occurs once. A hidden strict order gives ranks r(i), the number of explanations before penalty i. A penalty comes first precisely when r(i)≤f(i).

### 1. The original order

A prefix with p penalties and e explanations is called a cut. If k penalties precede their own explanations, then

    p ≤ e+k       and       e+k ≤ p+n.

Each penalty-first link contributes zero or one to p−e. Every other link contributes zero or minus one. The two inequalities for all cuts are also sufficient. Check them immediately before and after each penalty, and at the empty cut. They reduce to

    0 ≤ k ≤ n,
    i+1 ≤ r(i)+k       and       r(i)+k ≤ n+i        for every i<n.

Conversely, at an arbitrary cut use the previous penalty to get the left inequality and the next penalty for the right. At the ends the bounds on k suffice.

For a desired k, pair the first k penalties with the last k explanations in order, then the remaining penalties with the first n−k explanations. Explicitly f(i)=n−k+i for i<k and f(i)=i−k otherwise. This is a bijection. The pointwise inequalities make precisely the first k penalties precede their partners. This is the original public selection, [EveryTimestamp.possible_iff](lean/EveryTimestamp.lean), paired here with [StrictOrder.possible_iff](rocq/StrictOrder.v).

### 2. An interval of orders

Suppose the lower and upper ranks L and U are nondecreasing, L(i)≤U(i)≤n. Allow every nondecreasing rank r between them. With unknown links the exact test is

    0 ≤ k ≤ n,
    i+1 ≤ U(i)+k       and       L(i)+k ≤ n+i        for every i<n.

Necessity follows by relaxing the strict-order inequalities. For sufficiency take L before index k and U from k onward. At the join the list remains sorted. Before k the first inequality is automatic for the chosen rank. From k onward the second one is automatic. So the same cyclic shift works on this particular mixed order.

The low endpoint comes from U, which puts all penalties as late as allowed. The high endpoint comes from L. To see this directly, hold a pairing fixed and move its penalties later. Its score cannot rise. The two separate requirements on k above describe an interval. It may include values that neither extreme order can realize by itself.

### 3. Recovering links

For a fixed f, a link can change its score exactly when

    L(i) ≤ f(i) < U(i).

Start with U and replace its entries by L one at a time from the left. Every intermediate list is sorted. At step i the count rises by one for exactly the links satisfying this test. Every integer in the interval is visited. Its width is the number of such links.

If any index has L(i)<U(i), choose a bijection matching i to L(i). This is possible because L(i)<n. Two successive orders in that walk differ in score by one even for this fixed bijection. Consequently all bijections give an order-independent score, each considered separately, exactly when all ranks are fixed. This does not imply that different bijections have equal scores.

### 4. Back to printed timestamps

Let L(i) count explanations in earlier minutes, and U(i) count those in earlier or equal minutes. A rank between L(i) and U(i) puts all strictly earlier explanations before the penalty and all strictly later ones after it. The converse follows by counting. Every sorted intermediate rank list defines an actual interleaving. Print explanations in order until the next penalty’s rank is reached, print that penalty, then continue. This respects every strict time comparison.

For fixed links, L(i)≤f(i)<U(i) now says exactly that the two timestamps coincide. If ties are instead treated as genuinely simultaneous, strict earlier-minute scoring equals the score on U. This is a choice of meaning.

### 5. Keep each type together within a minute

Choose one block order independently for each minute. Penalties first uses L on that entire group. Explanations first uses U. These orders are always legal. Suppose k passes the free test. A group must put penalties first if some i in it has U(i)+k>n+i. It must put explanations first if some j in it has L(j)+k≤j. In the absence of a conflict, put penalties first only in the groups that require it. The pointwise criterion verifies the resulting order.

If one group contains both demands, no block order can work. Such a conflict already implies free feasibility. To check the left free inequality for indices before i, use k>i, which follows from U(i)≤n. From i onward use monotonicity of U and U(i)+k>n+i. For the right free inequality up to j use monotonicity of L and L(j)+k≤j. After j use k≤j and L≤n.

The two proofs check this exact missing-count test. They also verify that some count is lost exactly when there are penalty indices i and j at a common time with

    n+i+L(j) < U(i)+j.

Here is the translation to plain bucket sizes. Inside a minute L and U are constant, so take i as the first penalty and j as the last. For x penalties and y explanations in the minute, j−i=x−1 and U(i)−L(j)=y. The condition is x+y≥n+2. An all-explanation minute can never be that large.

Write δ for earlier penalties minus earlier explanations. The missing integers then satisfy

    n+δ−y < k < δ+x.

Exactly x+y−n−1 values disappear. At most one bucket can be that large because there are only 2n events. For the opening case n=4, δ=−1, x=y=3, so 0<k<2. Only one disappears.

### 6. A specified matching under the block rule

Start at the strictly earlier-minute count. In any minute, putting penalties first adds exactly the number of linked pairs in that same minute. Each minute can make the choice independently. The additional counts are therefore subset sums of the per-minute tied-pair counts. This is a hand argument and a software check. The formal block criterion in section 5 allows every bijection.

## Unresolved

The old partner-query and cell-query prices are different problems. A claim about a decision cost under clock uncertainty requires a separate model of which observation is available when.
