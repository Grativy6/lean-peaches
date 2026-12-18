# How much geometry survives the handoff?

[Chapter](README.md) · [Proof](MixedRecovery.lean) · [Replay](MAP.md)

**Choose a sufficiently large report.** For all nonnegative integers $e,t$, the exact minimum number of fixed, labelled, within-report distance measurements that withstand $e$ known erasures and $t$ unknown substitutions is

$$
\boxed{m_{\min}=6+e+2t.}
$$

All the readings can come from **one** report. Its required size is a separate question. With exactly 17 marks and one net mark, we checked a design that attains the bound for every $e+2t\le 14$. A fixed report cannot attain it indefinitely.

![The received and corrected squares for twenty readings, with four erasures and five substitutions.](mixed.svg)

## Why a lie costs two

An erasure takes out the same slot for everyone. A disputed number can be a lie in one candidate history and the truth in another.

Suppose two candidate geometries agree outside $e+2t$ slots. Mark up to $e$ of the disputed slots missing. Split the remaining disputes into two groups of size at most $t$. Use the first candidate’s answers for one group and the second candidate’s for the other. Each candidate can explain the same received message with at most $t$ lies.

Conversely, two candidates that both fit the received message must agree outside the erasures and their two sets of possible errors. **They agree in at least $m-e-2t$ places.** If every such set determines the geometry, the two candidates have to give the same answer to every within-report question.

## Which sets determine the geometry?

Use the [pair-sum setup](PAIR-SUMS.md) on four axes. The pair sums $q_i=p_i^++p_i^-$ may be arbitrary vectors in any real inner product space. Put the six squared distances $x_{ij}=\|q_i-q_j\|^2$ in the order AB, AC, AD, BC, BD, CD.

A probe measures the ordinary distance between two allocations in a common report. Other probes may use other reports. For allocation difference $w=a-b$, the square of the measurement is

$$
r(w)x=-\sum_{i<j}w_iw_jx_{ij}.
$$

The comparison labels fix the rows $r(w)$ before any values arrive. Recovering $x$ recovers every labelled distance within every report. We make no promise about the original individual marks or distances between reports.

**Exact criterion.** Every set of rows left by deleting at most $e+2t$ slots must have rank six. This is an equivalence, even for a nonlinear decoder. The [six-cut construction](PARITY.md#could-a-better-choice-of-six-survive) shows why. Every formal table difference can be written as the difference of two realizable Euclidean tables. A nonzero kernel vector therefore gives two genuine candidates for the ambiguity above.

Fewer than six rows cannot have rank six. This proves the lower bound. At equality, it remains to build actual comparisons for which *any six* rows work.

## The missing fifth power

Number the readings $u=1,\ldots,m$. Take $T=1+m+m^3$ cancelling pairs. For each $u$, measure the distance between

$$
(1,u,u^3,T-1-u-u^3)\quad\text{and}\quad(0,0,0,T).
$$

Both are nonnegative integer allocations of the same $T$ pairs. Any signed balances can be held fixed. The squared distance is

$$
\left\|(q_A-q_D)+u(q_B-q_D)+u^3(q_C-q_D)\right\|^2.
$$

Multiplying out gives six powers with six recoverable coefficients.

| Power | Coefficient |
| ---: | --- |
| 0 | $x_{AD}$ |
| 1 | $x_{AD}+x_{BD}-x_{AB}$ |
| 2 | $x_{BD}$ |
| 3 | $x_{AD}+x_{CD}-x_{AC}$ |
| 4 | $x_{BD}+x_{CD}-x_{BC}$ |
| 6 | $x_{CD}$ |

Where did degree five go? No two of $0,1,3$ add to five.

Suppose two such polynomials agree at six distinct positive arguments. If their difference is nonzero and has degree below six, it has too many roots. At degree six, it must be a nonzero multiple of the product of the six linear factors. Its fifth-degree coefficient would be minus the leading coefficient times the sum of the six positive arguments. That cannot be zero. So the difference vanishes, and the six coefficients give back all six squared distances.

Lean checks the same argument by successive divided differences. Removing each root adds it to a running sum. The last linear factor cannot vanish at a positive argument unless its leading coefficient vanishes.

The cubic pair budget is a sufficient construction. The minimum number of pairs can be much smaller.

## Put both eighth readings in the same message

For 17 marks with one net positive A, eight pairs remain. Keep [the Porch’s first eight comparisons](ONE-LIE.md#keep-the-seven-and-add-one). Put [the alternative eighth comparison](EIGHT.md) in slot 9. The two answers in our crooked example are **186 and 597**, as squares.

The following table specifies all 20 probes. For each row, put the positive entries on one side and the absolute values of the negative entries on the other. Park unused pairs on A on both sides. Common pairs translate both endpoints equally, so the [script](check_mixed.py) can retain the earlier shared-letter comparisons in slots 1–7.

| Slot | $w=(A,B,C,D)$ | Slot | $w=(A,B,C,D)$ |
| ---: | --- | ---: | --- |
| 1 | (1, −1, 0, 0) | 11 | (2, −4, 3, −1) |
| 2 | (1, 0, −1, 0) | 12 | (2, −1, −4, 3) |
| 3 | (1, 0, 0, −1) | 13 | (3, 2, −1, −4) |
| 4 | (0, 1, −1, 0) | 14 | (4, −3, −3, 2) |
| 5 | (0, 1, 0, −1) | 15 | (5, 2, −6, −1) |
| 6 | (0, 0, 1, −1) | 16 | (5, −6, −1, 2) |
| 7 | (1, 1, −1, −1) | 17 | (3, −1, −7, 5) |
| 8 | (1, 2, −4, 1) | 18 | (3, 5, −2, −6) |
| 9 | (1, 7, −3, −5) | 19 | (7, −5, 1, −3) |
| 10 | (4, −1, −2, −1) | 20 | (2, 1, 5, −8) |

Exact integer elimination checked **all 38,760 six-row determinants**. None vanished. The smallest absolute determinant was 1. For any $m$ from 6 through 20, take the first $m$ rows. Any six of them still work.

The test erased slots 2, 6, 13 and 17. It changed slots 3, 7 and 15 and exchanged the answers in slots 8 and 9. The decoder received the labelled rows and the damaged squares, with erasure positions marked. It tried six present equations at a time and accepted a solution only if at most five present equations disagreed. It found all five changes and restored all **13,530** distances among the 165 allocations.

## Why the same 17 marks cannot last forever

At equality, proportional rows are forbidden. They would make any six containing both dependent. A fixed budget offers finitely many directions. Eight pairs give 841 primitive allocation differences up to sign.

Here is a tighter upper bound for this report. Group differences by the direction of $(w_A,w_B)$ up to a nonzero scalar. Assign $(0,0)$ to any group. The exact enumeration in the script gives 66 groups.

Any two groups together can hold at most five readings. Indeed, multiply the two nonzero linear forms that vanish on their respective directions. The result is a nonzero quadratic $a w_A^2+b w_Aw_B+c w_B^2$. Since the four entries of $w$ sum to zero, this quadratic is exactly the reading row applied to the nonzero table

$$
(a+c-b,\ a,\ a,\ c,\ c,\ 0).
$$

Six readings in those two groups would all annihilate that table. Thus at most one group can hold three or more readings. If the largest holds three, the other 65 hold at most two each. If it holds four or five, the limit is smaller. **The largest packet for which any six work lies between 20 and 133.** The exact maximum stays open here. Longer packets can still protect information by spending more than the minimum number of readings.
