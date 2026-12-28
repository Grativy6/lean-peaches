# How much information did the log lose?

[Puzzle](README.md) · [Paired proofs](MAP.md) · [Numerical tests](CARD.md)

## Human notes

28 December 2026 · Room A on Dust for Chris Pang. In this model the reader may stop at any nonnegative integer t. The score is cumulative gross value minus c times t. Each gross increment is nonnegative. The examples have a finite inventory and give zero additional gross benefit beyond the list. Strict best means beating every other stopping point, including zero.

### 1. One neighboring exchange

A swap of replies i and i+1, numbered from one, changes only the value at stop i. With different strict winners, the changed boundary is one of them. If it was the old winner, the new winner pays exactly what it used to pay and was worse. If it is the new winner, it improves on the unchanged old winner.

In the [original theorem](lean/Twins.lean), for any n≥3 take gross values 6,1, then n−3 copies of 4, then 6,3. At cost four the first stop gives two, the middle plateau gives minus one, stop n gives one and the full list gives zero. After exchanging the first two replies the first stop drops to minus three. Stop n wins. Every new option is worse than the old optimum.

### 2. Separated exchanges

Write u(t) for the old net scores and v(t) for the new ones. There are two nonoverlapping adjacent exchanges, at the old strict best stop a and the new strict best stop b. Thus |a−b|≥2. In the formal sources the zero-based reply indices are i=a−1 and j=b−1.

Let X=u(a), Y=v(b), W=Y−X, d=u(a)−v(a), h=v(b)−u(b). At the old winner, write its incoming and outgoing net increments as x and −r. Both x and r are positive integers. Swapping them costs d=x+r. Both neighboring scores X−x and X−r survive unchanged. The new winner must beat both, so

    W > −min(x,r) ≥ −floor(d/2).

Apply the same argument in reverse at b. Its incoming and outgoing increments after the edit are z and −s. Thus h=z+s and W<min(z,s)≤floor(h/2). In particular d and h are at least two.

### 3. Every integer inside the bounds is attainable

Given d,h≥2 choose x=floor(d/2), r=d−x, z=floor(h/2), s=h−z and c=max(r,s). For any allowed integer W take m=r−z+W. It lies between 1−c and c−1. The first six **net** increments are

    1, x, −r, m, −s, z.

Append the integers from 1−c through c−1 in ascending order, omitting just m. Add c to every increment to obtain the actual reply values. They are nonnegative. Across W the same multiset of replies is used, since m merely moves from the tail to position four. Swap 2 with 3 and 5 with 6.

| Stop | Before | After |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 1 | 1 |
| 2 | 1+x | 1−r |
| 3 | 1+x−r | 1+x−r |
| 4 | 1+x+W−z | 1+x+W−z |
| 5 | 1+x+W−h | 1+x+W |
| 6 | 1+x+W−s | 1+x+W−s |

The strict inequalities on W put both winners above every shared stopping score in this table. After stop six, nondecreasing increments cannot create a better interior maximum. The last score is 1+x−r+z−s≤1. This proves both winners are unique. Thus a single report including the cost, inventory, stops, original best value and changes at every stop can realize the entire interval.

### 4. One more reading and the exact alphabet

In a reported case the old score at the new stop b determines the outcome.

    W = u(b)+h−X.

Number the possible changes from zero using W+floor(d/2)−1. The range has exactly floor(d/2)+floor(h/2)−1 entries. The counter can send the number and the reader can invert it.

To show that smaller alphabets fail, use the common inventory family. A proposed extra mark may depend on the whole original row. All other disclosed information agrees. Hence its labels on that family must be distinct. In Lean we feed these labels to [#155’s original necessity theorem](lean/TheLastMeter.lean) with every position in the same bin. Rocq uses the [matching capacity result](rocq/Meter.v) from its companion. The price is worst-case at fixed d and h. A given pile may admit fewer possibilities.

### 5. Let the two exchanges overlap

The adjacent boundary indices now differ by one. At any exchange, the new and old scores at that stop add to the sum of the two neighboring scores. If the first exchange straddles the old winner, its score falls below both neighbors. A second exchange straddling one of those neighbors therefore leaves it below its own other neighbor. It cannot be the new strict winner.

If the new winner’s exchange goes first, write the intermediate scores as u′. At b, u(b)+Y=u(b−1)+u(b+1)<2X. The strict inequality uses the uniqueness of X. At a, X+v(a)=v(a−1)+v(a+1)<2Y. Hence

    −d < 2W < h.

For d,h≥1 every integer satisfying this bound occurs. Start with net increments d+W, W−h, W at cost d+h, adding that cost to get gross values. Swap replies 2 and 3 first, then 1 and 2. The old and new strict best stops are 1 and 2. The best scores are d+W and d+2W respectively. The construction for this broader range does not require a single stock across W.

### 6. Any chosen set of outcomes

Take a positive integer c and a nonempty finite list S of integers strictly between −c and c. Here both logged changes have magnitude 2c, the old and new stops are 2 and 5, and the old best is 2c. Use a stock of net increments consisting of

    c, c, −c, −c, c

plus a pair −c,v for each v in S. Again add c to get gross reply values.

For any chosen w in S, put the first seven increments in the order c,c,−c,w,−c,c,−c. Append the unused pairs −c,v. Before and after the two swaps the best scores are 2c and 2c+w. No later prefix can win because each remaining pair starts negative and has negative sum.

Conversely all increments lie between −c and c. A drop of 2c forces the second and third increments to be c,−c. A rise of 2c forces the fifth and sixth to be −c,c. So the change between best scores is exactly the fourth increment. The separated bound excludes ±c. The only remaining choices are elements of S. This proves the full equivalence, including the exclusion of all gaps the user selected. It uses 5+2|S| replies, with repetitions counted.

## Unresolved

The construction gives a sufficient length. For a cost of two, a seven-reply pile can already keep just the two opposite outcomes. The paired theorem makes no length-optimality claim. Tied optima, changing costs or edits elsewhere have their own assumptions.
