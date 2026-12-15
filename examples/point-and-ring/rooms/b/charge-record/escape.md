# How to hide a fast ring from finitely many charge readings

[Claim](README.md) · [Flow and meter definitions](reach.md) · [Numerical control](direct.py) · [Finite-record logic](Footprint.lean)

Take a fixed measurable load $0\le\gamma(t,r)\le h(r)\le H<\infty$ on $0\le t\le3$, with $h$ nonincreasing. Read cumulative charge at finitely many fixed times through 3. Suppose $\liminf_{r\to\infty}rh(r)=0$. Choose radii $M\to\infty$, $M\ge100$, with $M h(M/2)\to0$ by doubling a witnessing sequence.

The reference is the loaded evolution of $e^{-q/2}/4$. A sound test accepting every reference display must have the reference in the band. Assume that here. The following allowed challengers share its exact central display within any prescribed positive relative error and have their peak outside.

## Build a ring with the permitted rows

Set $C=e^{3H},\ n=\lfloor(M/100)^2\rfloor,\ x=2^{-q/M^2}$. Add to the original angular field
$$
 G_M(q)=\frac{C}{M}[4x(1-x)]^n
 =\frac{C4^n}{M}\sum_{j=0}^n (-1)^j{n\choose j}
   e^{-(n+j)(\log 2)q/M^2}.
$$
Each term has allowed width $a_j=M^2/((n+j)\log 2)>0$. Multiply its coefficient by $a_j^2$ to use the board’s $e^{-q/a_j}/a_j^2$ convention. Each row is finite. The number of terms and coefficient size grow. The resulting angular field is nonnegative everywhere.

The height is at most $C/M$. For $|r-M|\le10$ we have $|1-r^2/M^2|\le21/M$. Since the derivative of $2^t$ on $[-1,1]$ is at most 2, $|2x-1|\le42/M$. Thus
$$
 [4x(1-x)]^n=[1-(2x-1)^2]^n
 \ge1-n(42/M)^2>.82.
$$
At time 3 the free heat increment in four dimensions has expected squared length 12, hence probability at least .88 of moving at most 10. The loaded speed from this added row at radius $M$ is therefore at least $C e^{-3H}(.82)(.88)>.72$. The reference adds nonnegative speed there. Through radius 3, the combined speed at time 3 is at most $3/64+3C/M$. For sufficiently large $M$ every maximum is outside radius 3.

## The work of the added row tends to zero

Write $G_M(t)$ for the solution from this added field alone. Its energy never increases, by the [heat comparison](reach.md) with unit weight. Its initial energy is $O(C^2M)$. Indeed, putting $z=q/M^2$ gives
$$
 E(G_M(0))=\tfrac{\pi}2 C^2 M^2
 \int_0^\infty z[1-(2^{1-z}-1)^2]^{2n}\,dz.
$$
On $[0,4]$, $|2^{1-z}-1|\ge|z-1|/16$ by the minimum derivative magnitude. The bracket to power $2n$ is bounded by $\exp(-n(z-1)^2/128)$. The integral there is $O(n^{-1/2})$. Beyond 4, $4x(1-x)\le2^{-z/2}$, giving an exponentially small tail. This proves the energy estimate.

- For $r\ge M/2$, total mechanical work through time 3 is bounded by $6h(M/2)E(G_M(0))\to0$.
- For $r\le M/2$, the field is exponentially small uniformly to time 3. On the initial disk of radius $2M/3$ the bracket to power $n$ is at most $e^{-n(5/9)^2/256}$. A free heat increment $Z$ of variance at most 3 per coordinate has $\mathbb E e^{|Z|^2/12}\le4$, by four one-dimensional Gaussian integrations. The chance of moving farther than $M/6$ is at most $4e^{-M^2/432}$. Hence on this inner region the loaded field is at most $C/M$ times the sum of those two bounds. The integral of $q\,dq$ through $M^2/4$ grows as $M^4/32$, which is dominated by this exponential decay. Multiplying by the bounded rate and integrating in time still gives work tending to zero.

## Cross terms and zero displays

For a prescribed reading time let $B_0$ be the reference work and $J_M$ the work of the added field alone through that time. Linearity and Cauchy with measure $\pi q\gamma\,dq\,dt$ show that the combined work differs from $B_0$ by at most $J_M+2\sqrt{B_0J_M}\to0$.

If $B_0=0$, the loaded reference is strictly positive by heat comparison. The load has zero measure for that integral and the challenger pays exactly zero too. For $B_0>0$ the central reference reading is eventually in the challenger’s allowed interval for any positive relative tolerance, using the same gain. Finitely many times have a common sufficiently large $M$. The resulting single record supports opposite answers about the band. Arbitrarily close work alone would not prove equality at zero tolerance.

## Independent scale check

[direct.py](direct.py) integrates **instantaneous** power at time zero for this family with $C=1$. Changing $C$ multiplies both columns by $C^2$.

| Radius | Gaussian terms | $1/\sqrt{1+r^2}$ | $1/(1+r^2)$ |
|---:|---:|---:|---:|
| 400 | 17 | 577.570 | 1.42567 |
| 1,600 | 257 | 568.642 | 0.35512 |
| 6,400 | 4,097 | 568.084 | 0.08876 |
| 12,800 | 16,385 | 568.056 | 0.04438 |

The calculation uses the positive product to avoid cancellation from huge alternating coefficients. A separate exact binomial check compares the two expressions on a rational input for powers 1 through 19. The table illustrates the role of circumference. The proof above concerns accumulated work under load and includes its cross term.
