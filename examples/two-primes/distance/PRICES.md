# A price test for two Green stops

[Seven stops](README.md) · [Many Green stops](GROWING.md) · [Replay](MAP.md)

This version also covers Quiet points outside the Green interval. Use two fixed Green stops $L,R$, finitely many Quiet stops and a fixed question $h$ about the second stop. Allow any natural crossing costs, the same in both directions. Only switches count here. Each starting row can use the cheaper approach from Green. All future menus are shared.

## What the far end can do

Let $a$ be the cheapest crossing. Call its endpoints $L$ and $u$. Subtract $a$ from every leg for the moment. At Quiet $i$, write the two remaining charges as $l_i,r_i$, so $l_u=0$. Keep three quantities.

| Quantity | What it pays for |
|---|---|
| $p_i = \min(l_i,r_i)$ | Getting to $i$ from either end |
| $s = \min_i r_i$ | One cheap leg at $R$ |
| $K = \min_i (r_i + l_i)$ | Crossing from $R$ through some Quiet stop to $L$ |

From $L$ we can shuttle for zero extra. From $R$, for $t$ more switches, the best excess is $\min(ts,K)$. Stay on that side and every leg costs at least $s$. Visit $L$ and the two legs bringing you across cost at least $K$. Both alternatives are attainable when $t≥2$. For $t=0,1$, use $K≥s$.

Therefore, after $n≥1$ further switches, the least total fare through $i$ at visit two is

$$
(n+1)a + p_i + \min\big(l_i, r_i + \min((n-1)s,K)\big).
$$

With no further switch it is simply $a+p_i$. [Lean calculation, line 104](TravelTable.lean)

## Which three to keep

Save $u$. If all answers agree, stop. Among the rivals $h(i) ≠ h(u)$ pick $v$ minimizing $p_i$ and $w$ minimizing $p_i+l_i$. Ties can be settled either way. The choice costs us at most two more rows.

The best rival going straight to $L$ is $w$. A rival going to $R$ pays at least $2p_v$ before the rest of the trip. If $v$ got its cheapest entry from $R$, it attains that price. If it came from $L$, it can go back to $L$ for $2p_v$ and stay there for free. This proves sufficiency even when the roles overlap. [Lean selection, line 28](ThreeRows.lean) · [Preservation, line 86](ThreeRows.lean)

To decide if $w$ is ever needed in addition to $u,v$, calculate

$$
M = p_w+l_w-2p_v,\qquad J = p_v+l_v-2p_v.
$$

Both are nonnegative. Our saved rival $v$ can match the best left return if $J≤M$. Otherwise it must have approached from $R$, where it can use the shuttle or the crossing. After $n≥1$ further switches the pair loses exactly when

$$
M<J,\qquad M<K,\qquad M<(n-1)s.
$$

Thus there is no loss if $s=0$ or $M≥\min(J,K)$. In every other case the first loss is at $2+\lfloor M/s\rfloor$. [Lean cutoff, line 135](ThreeRows.lean)

## The bridge matters

Put Green at 4 and 7. Quiet stops are 1, 5 and 9. Ask for the actual second stop. Save 5 and 9. The third contender is 1.

| Approach | Four further switches | Total |
|---|---|---:|
| 4 → 1 | → 4 → 5 → 4 → 5 | 9 |
| 7 → 9 | → 7 → 9 → 7 → 9 | 10 |
| 7 → 9 | → 7 → 5 → 4 → 5 | 8 |

Ignoring the last option predicts a false error after four switches. Here $s=1$, $J=3$, $M=2$, **$K=1$**. The crossing through 5 saves the pair for every length. [Lean check, line 42](Controls.lean)

For a metric with the same two menus, subsequent repeated requests can be contracted by the triangle inequality. If the price depends on direction, on the past route or on a changed future menu, rederive the cost before trusting this test.
