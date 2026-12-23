# Only twenty-three

[Lean proof](ElevenSwaps.lean) · [Replay map](MAP.md)

**When up to eleven labeled runs can change, twenty-three is the only run count where adding a common warning costs another bit.** The sender must identify the changed subset exactly within the promise. The guarded version must return one distinct warning for every violation.

At twenty-three runs, the sizes of a subset and its complement add to twenty-three. Exactly one size is at most eleven. Half of all subsets are therefore legal, including the empty one. They fill $2^{22}=4,194,304$ labels. Reporting a twelfth change needs a 4,194,305th label and a twenty-third bit.

## Why the proof covers every n

The earlier odd-limit rule, applied at m = 5, gives the product of the odd numbers through eleven, 10,395. The associated sum of weights is 19,524. Its largest power-of-two factor is 4. The largest power of two at most 10 is 8. Any paid warning therefore forces

$$n\ge23,\qquad n+1\mid 10395\cdot4\cdot8=332640.$$

The complementary divisor pair has at least one member at most 576 since $577^2>332640$. Lean checks both members of every such pair, retaining the ones at least 24. Exactly 173 eligible run counts result. For each, the proved row recurrence computes the sum of the first twelve binomial coefficients and checks the power-of-two condition with integer arithmetic. Only $n+1=24$ works.

For n at most eleven the sum is also a power of two. A twelfth change is impossible there. The statements **eleven_iff** and **eleven_power_cases** keep these questions separate.

## Turn the table around

With twenty-three runs, the only allowances where the extra warning costs another bit are 0, 3 and 11. The zero allowance is the empty-set case. The two positive allowances satisfy

$$S_3(23)=2048,\qquad S_{11}(23)=2048^2.$$

Lean checks this numerical relation. It does not assume that the two reports or their histories correspond.
