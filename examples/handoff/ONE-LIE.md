# Eight distances, one lie

[Chapter](README.md) · [Proof](OneLie.lean) · [Replay](MAP.md)

![Find the incorrect distance using the two check totals.](one-lie.svg)

The fourth square should be 13. Both check totals identify it.

## What the receiver knows

Keep the [four-axis setup](PARITY.md#what-counts-as-a-measurement). Each slot measures one ordinary distance between two allocations of the same report. Comparisons and labels are fixed in advance. Pair sums $q_i=p_i^++p_i^-$ live in a real inner product space and can form any shape, including a collapsed one.

The receiver gets eight real values. At most one can differ from the true distance, by any amount, in any slot. The receiver must find the changed slot if there is one, recover the true value and answer **every** labelled distance query within any report. We use exact arithmetic. Multiple errors, missing labels and roundoff are outside this guarantee.

## Why seven cannot work

Suppose a packet corrects one unknown error. Remove its first slot. The remaining packet must survive one **known erasure**.

To see why, imagine two geometries that agree everywhere except possibly the removed slot and the erased slot. Assemble one message using the first geometry’s first slot and the second geometry’s remaining slots. The first sees at most one error where the erasure was. The second sees at most one error in the first slot. A successful decoder must give the same answer to every question for both geometries.

So the remaining packet still determines all distances after one erasure. The [previous lower bound](PARITY.md#could-a-better-choice-of-six-survive) says it needs at least seven readings. Add back the first slot and we need **at least eight**. The argument allows any decoder and comparisons from different reports.

## Keep the seven and add one

Use the six squared distances $x_{ij}=\|q_i-q_j\|^2$ in the order AB, AC, AD, BC, BD, CD. The seventh square is $P=\|q_A+q_B-q_C-q_D\|^2$.

For the eighth reading compare **ABBD with CCCC**. These allocations differ by $w=(1,2,-4,1)$. The [pair-sum identity](PAIR-SUMS.md#even-a-crooked-triangle-keeps-a-complete-record) gives

$$
\begin{aligned}
Q&=\|q_A+2q_B-4q_C+q_D\|^2\\
 &=-2x_{AB}+4x_{AC}-x_{AD}+8x_{BC}-2x_{BD}+4x_{CD}.
\end{aligned}
$$

All eight measurements fit in one report. For four pairs, park two extra pairs on A in each of the first seven comparisons. At a larger budget add the same allocation to both sides of every comparison. Common offsets cancel.

| Slot | Compare | True square | H | K | Slope $K/H$ |
| ---: | --- | --- | ---: | ---: | ---: |
| 1 | AC with BC | $x_{AB}$ | 1 | 2 | 2 |
| 2 | AB with BC | $x_{AC}$ | −1 | −4 | 4 |
| 3 | AC with CD | $x_{AD}$ | −1 | 1 | −1 |
| 4 | BD with CD | $x_{BC}$ | −1 | −8 | 8 |
| 5 | AB with AD | $x_{BD}$ | −1 | 2 | −2 |
| 6 | BC with BD | $x_{CD}$ | 1 | −4 | −4 |
| 7 | AB with CD | $P$ | 1 | 0 | 0 |
| 8 | ABBD with CCCC | $Q$ | 0 | 1 | vertical |

### Why these particular letters?

The old check uses $(1,1,-1,-1)$. Divide the new allocation difference $(1,2,-4,1)$ component by component by the old one. We get $(1,2,4,-1)$. The six pairwise products are **all different and nonzero**. They are precisely the first six slopes. The two check slots have the horizontal and vertical lines to themselves.

## Locate and correct the error

Let $v$ be the vector of received squares. Compute $R=H\cdot v$ and $S=K\cdot v$. Each check is zero on the true packet. If slot $i$ has a squared error $\delta$, then

$$
(R,S)=\delta(H_i,K_i).
$$

The size and sign of the error move the point along a line. **Which line it lands on tells us the slot.**

1. If both checks vanish, keep the squares. Otherwise find the unique $i$ satisfying $H_iS=K_iR$. This works on the vertical line too.
2. Subtract $R/H_i$ from that square when $H_i\ne0$. In the vertical case subtract $S/K_i$.
3. Take nonnegative square roots and compare with the original received values. This final comparison even catches a sign flip that squaring made invisible. On a clean packet it flags nothing.

The restored first six squares give every other squared distance by $-\sum_{i<j}w_i w_j x_{ij}$, where $w$ is the difference of the two requested allocations.

## Back to just two pairs

ABBD needs four pairs. Can the ten allocations of the original [two-pair puzzle](HIDDEN.md#put-two-pairs-somewhere) already carry this much protection? Yes, if we change the comparisons. The same two-check decoder works with the following rows.

| Slot | Compare | U | V |
| ---: | --- | ---: | ---: |
| 1 | AD with BD | −3 | −2 |
| 2 | AD with CD | −3 | 2 |
| 3 | AD with DD | −3 | −4 |
| 4 | AA with BC | 1 | −1 |
| 5 | AA with BD | 1 | 2 |
| 6 | AB with CD | 1 | 0 |
| 7 | CD with DD | 1 | −2 |
| 8 | BC with DD | 0 | 1 |

Again, the eight lines are distinct. Write the repaired squares as $v_1,\ldots,v_8$. Slots 1, 2, 3 and 7 supply AB, AC, AD and CD. The two remaining entries are

$$
x_{BC}=2v_1+2v_2-v_4,\qquad x_{BD}=2v_1+2v_3-v_5.
$$

This design works in any single report with at least two cancelling pairs by parking the rest. With a single pair, only direct edge readings and zero distances are available. Among eight such readings, some edge occurs at most once. [The two drawings](Comparison.lean) can disagree on just that edge, so a single substitution can hide the entire difference.
