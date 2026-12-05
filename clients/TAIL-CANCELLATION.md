# When do the two errors cancel enough?

At cutoff 17, look at address 37. The row fitted through 17 reads a little low, with error about $+0.069$. The row fitted through 34 reads a little high, with error about $-0.106$. Averaging leaves an error of about $-0.018$. Both rows had positive errors one cell earlier. At a prime outside their supports both readings rise by one, so both errors fall by one. A shared step can put the two readings on opposite sides of the target. [Reading-jump theorem and accounting](TailCancellation.lean) · [Kernel-checked examples](TailCancellationCheck.lean)

## Three prices for the same cells

Let $x_k=1-b_H(k)$ and $y_k=1-b_{2H}(k)$. The new row is their midpoint in the sense that its error is $(x_k+y_k)/2$. Use the midpoint row’s own window and write $w_k=1/[k(k+1)]$. Every cell through $H$ is exact, and $y_k=0$ through $2H$. The signs first matter after that.

| Price | Compute on the same window | At 17 |
| --- | --- | ---: |
| Least charge possible with these magnitudes, $L$ | $\sum w_k(\lvert x_k\rvert-\lvert y_k\rvert)^2/4$ | 0.009228086 |
| Charge with the actual signs, $B$ | $\sum w_k(x_k+y_k)^2/4$ | 0.021718383 |
| Charge with both errors aligned everywhere, $U$ | $\sum w_k(\lvert x_k\rvert+\lvert y_k\rvert)^2/4$ | 0.024193441 |

Opposite signs earn $C=\sum w_k\max(-x_ky_k,0)$. Matching signs spend $R=\sum w_k\max(x_ky_k,0)$. The exact identities are **$B=U-C=L+R$**. The prices at the two extremes describe what changing signs cell by cell would cost. The physical rows determine their actual signs. [Finite sign theorems](TailCancellation.lean)

The square budget allows a bill of $t=\sqrt{H+1}$. If $U\le t$, every choice of signs passes. If $L>t$, even perfect opposition cannot compensate for the difference in magnitudes. In between, the actual signs pass precisely when $C\ge U-t$. Along passing cutoffs where $U/t$ grows without bound, the fraction $C/U$ must tend to one.

At 17 the signs oppose on 91 of the 258 addresses past 34 and agree on 167. The 91 save about 0.002475058. Try three allowances on these same numbers. At 0.009 even the least charge is too high. At 0.023 the observed cancellation decides the outcome. At the actual allowance $\sqrt{18}$, there is room even with every sign aligned. Lean also checks that the **entire infinite aligned charge at 17 is less than one** using 384 cells and a bound for everything later. [Seventeen in Lean](TailCancellationCheck.lean) · [Exact rational prices](../checks/tail-cancellation-results.json)

## Every cutoff through 65,536

Two integer calculations certified that the square of the **whole infinite aligned charge** is at most $H+1$ for every integer $1\le H\le65{,}536$. This also bounds the actual bill on its finite window. Both calculations cover the 65,536 cutoffs in 80 adjacent intervals. In the last interval, $64{,}239\le H\le65{,}536$, the second calculation bounds the aligned charge by 110.209. The smallest bill allowance in that interval exceeds 253. The published data gives both upper bounds for every interval in units of $10^{-12}$. [Interval receipts](../checks/tail-cancellation-results.json)

The calculation uses one arithmetic identity. Let $\mu$ be the Möbius function, $M(n)=\sum_{d\le n}\mu(d)$, $S_N=\sum_{d\le N}\mu(d)/d$ and $D_N=(N+1)S_N-M(N)$. For $k\ge1$,

$$
1-b_N(k)=\sum_{1\le j\le\lfloor k/(N+1)\rfloor}
             \bigl(M(\lfloor k/j\rfloor)+D_N\bigr).
$$

It follows by counting the same pairs $jd\le k$ with $d>N$ in the other order. The upper bound can therefore vary with the actual Möbius sums. [Divisor count and sign bounds](MertensEnvelope.lean) · [Origin of the balanced input row](FirstPower.lean)

* The first calculation bounds the positive and negative values of each summand. When one sets a new running maximum, an increment of size $v$ first available at label $d$ contributes at most $v\lfloor k/d\rfloor\le kv/d$ to the total. On an address block it uses the cheaper of that growing bound and the uniform bound from the row’s coefficients. [Reader](../checks/tail_cancellation.py)
* The second calculates $\mu$ with a separate sieve. It bounds each quotient term directly over the rectangle of cutoffs and addresses. A term that can fall outside the sum must have zero included in its interval. Its global cap comes from centering the remainder columns at $1/2$. Both methods charge all remaining addresses using $\sum_{k>T}w_k=1/(T+1)$. The largest summatory input is 8,388,608. Direct rational checks at six small cutoffs compare the two ways of reading an individual address. [Independent checker](../checks/test_tail_cancellation.py)

There is also a short sufficient test at any scale. Suppose the average error magnitude is at most $sk$ from $H+1$ through $T$, and at most $c$ at every address. The whole aligned charge is at most $(T-H)s^2+c^2/(T+1)$. A value below $\sqrt{H+1}$ pays the square budget immediately. The two range computations use several address blocks to get sharper bounds. [Lean theorem for the short test](MertensEnvelope.lean)

The general sign identities, record bound, block estimate and infinite-tail comparison are Lean theorems. The 65,536-cutoff coverage uses the two Python certificates. This chapter starts at the [published growing-window revision](https://github.com/Grativy6/lean-peaches/blob/3a021bc7e876c9d188a99a5acc6995c4925490cd/clients/PAID-WINDOWS.md).

## What can happen on an unbounded chain?

Take the cutoffs $h,2h,4h,\ldots$ for any fixed $h>0$. For **every** $\beta>0$, the midpoint bills are $O(H^\beta)$ along that entire chain if and only if the original bills are $O(H^\beta)$ there, with constants allowed to change. This includes $\beta=1/2$, the growth rate of the square budget.

To see why, write $v_j$ for the full residual vector at $2^j h$ and $m_j=(v_j+v_{j+1})/2$. Then $\|v_{j+1}\|\le\|v_j\|+2\|m_j\|$. A bound growing geometrically in $j$ remains within a constant multiple of itself when summed over earlier doublings. The converse follows from the triangle inequality, and the finite bill and whole squared norm differ by at most one. This argument needs control along the chain. Isolated successful cutoffs can still gain from opposite signs. [Lean proof for the actual bills](DyadicRates.lean)

## Replay

~~~sh
python3 checks/tail_cancellation.py --point 17
python3 checks/tail_cancellation.py --point 17 --json
python3 checks/test_tail_cancellation.py --limit 65536 --output results.json
sh checks/replay_tail_cancellation.sh
~~~

On 5 December 2026 Chris Pang asked what opposite errors could buy beyond twice the cutoff. Hearthline developed the two comparisons, the interval certificates and the doubling argument on Dust. The independent package uses the normalized balanced row from the [previous chapter](PAID-WINDOWS.md).

## Unresolved

The [sparse-cutoff follow-up](SPARSE-CUTOFFS.md) tests a first-cell nomination against the whole price, including a cutoff beyond the earlier range.

The independent square-budget route needs passing cutoffs arbitrarily far out. One route is to bound the two rows’ individual Möbius errors strongly enough that the aligned price already fits. Another is to find an unbounded sequence on which the measured opposite-sign credit pays the shortfall. The finite interval and the equivalence of growth rates along a complete doubling chain settle neither unbounded estimate. [Conditional zeta theorem](PaidWindow.lean)
