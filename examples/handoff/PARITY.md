# Seven distances, one missing

[Chapter](README.md) · [Proof](GeometricParity.lean) · [Replay](MAP.md)

![Three pairs of opposite vertices give a seventh reading.](parity.svg)

## What counts as a measurement?

Four axes carry signed marks with arbitrary vectors in a real inner product space. Write $q_i=p_i^++p_i^-$ and $x_{ij}=\|q_i-q_j\|^2$. A report fixes the signed balances and the number of cancelling pairs. An allocation records how many of those pairs went on each axis. Its full vector is a common offset plus $\sum_i a_i q_i$.

A measurement is one exact distance between two labelled allocations of the same report. Choose the comparisons before seeing the geometry. Different comparisons may come from different reports. The receiver knows the labels, the comparisons and which slot, if any, was erased.

Success means recovering **every distance inside every report** for all choices of the vectors. The original signed marks and the relative positions of different reports can remain ambiguous. There is no promise of regularity. A silently altered value, a lost label or a noisy reading is a different problem.

## Take all seven readings in one report

Place two pairs. Write AC for one pair on A and one on C. Comparing AC with BC cancels C, leaving $q_A-q_B$. Six comparisons like this recover the six entries of the squared distance table. Then compare AB with CD. This time there is no shared letter.

| Slot | Compare | Squared reading | Example |
| ---: | --- | --- | ---: |
| 1 | AC with BC | $x_{AB}$ | 4 |
| 2 | AB with BC | $x_{AC}$ | 9 |
| 3 | AC with CD | $x_{AD}$ | 26 |
| 4 | BD with CD | $x_{BC}$ | 13 |
| 5 | AB with AD | $x_{BD}$ | 18 |
| 6 | BC with BD | $x_{CD}$ | 29 |
| 7 | AB with CD | $P=\|q_A+q_B-q_C-q_D\|^2$ | 33 |

Expand the square in the last row. The result is the geometric parity check

$$
\boxed{x_{AB}+x_{CD}+P=x_{AC}+x_{AD}+x_{BC}+x_{BD}.}
$$

Every coefficient is $+1$ or $-1$. Square the six surviving distances, solve for the missing square and take its nonnegative square root. The check works even if the seventh slot itself disappears.

For the example, use $q_A=(0,0,0)$, $q_B=(2,0,0)$, $q_C=(0,3,0)$ and $q_D=(3,1,4)$. Erase slot 3. The left side totals 66, so $x_{AD}=66-9-13-18=26$. The distance between AC and CD is $\sqrt{26}$.

**Return to 17 marks.** Leave one unmatched positive on A and park six of the eight cancelling pairs on A. Move the other two as in the table. The parked pairs translate every point by the same vector. This works at any balance and any budget of at least two pairs. With only one pair available in the entire experiment, the AB versus CD comparison is unavailable.

Once the six squares are back, take any two allocations $a,b$ in a common report and set $w=a-b$. The [pair-sum identity](PAIR-SUMS.md#even-a-crooked-triangle-keeps-a-complete-record) gives

$$
\|F_z(a)-F_z(b)\|^2=-\sum_{i<j}w_iw_j x_{ij}.
$$

The Lean theorem `decode_correct` proves this recovery all the way from the six surviving ordinary distances to the ordinary distance for any requested comparison.

## Could a better choice of six survive?

[The missing-edge example](Comparison.lean) shows that the other five edges can fail to determine a missing sixth edge. A clever sender might try five *different* measurements. Here is why that fails too.

By the identity above, each fixed reading, once squared, is a linear function of the six entries $x$. We need six independent degrees of freedom **among realizable tables**. Some lists of six numbers cannot be squared distances at all.

Give each of $A,B,C,AB,AC,BC$ its own coordinate in $\mathbb R^6$. For coordinate $S$, pick a positive weight $t_S$. Each letter in $S$ gets coordinate $\sqrt{t_S}$ and the remaining letters get zero. D stays at the origin. These four points can be pair sums by taking the negative marks to be zero.

Each weight contributes to a squared distance exactly when its coordinate separates the two letters. The resulting table depends linearly on the weights and determines them uniquely. For example,

$$
t_{AB}=(x_{AD}+x_{BD}-x_{AB})/2,\qquad
t_A=x_{AD}-t_{AB}-t_{AC}.
$$

The other four follow by permuting A, B and C. Five linear readings of six weights must have a nonzero kernel. Take two distinct inputs with the same readings and shift both by a common vector large enough to make every weight positive. They still agree on all five readings. They now give actual Euclidean configurations with different tables. Since distances are nonnegative, matching squares also match as ordinary distances.

No decoder can distinguish those two cases. We need six surviving readings, hence at least seven sent. The seven above attain the bound.
