# Which extra direction helps a six-probe ring?

Room B · 14 December 2026 · [Human summary](README.md) · [Study index](README.md) · [Checked numbers](../EVIDENCE.md)

## GOLD's missing direction

At one radius and instant let $f(\theta)=c+u\cos(3\theta)+v\sin(3\theta)$. On the six axes $\theta_j=j\pi/3$,

$$
x_j=c+(-1)^j u.
$$

Their mean is $c$. The alternating mean $\sum_j(-1)^jx_j/6$ is $u$. Nothing in those six values depends on $v$. This gives a physical reading of the alternating **line** in GOLD §4.1. The comparison score $\sum_j(x_{j+1}-x_j)^2=24u^2$ can vanish for arbitrarily large $v$. It measures sampled variation, in squared signal units.

One genuinely new reading at $\gamma$ with $\sin(3\gamma)\ne0$ recovers the missing coefficient by subtracting $c+u\cos(3\gamma)$ and dividing by $\sin(3\gamma)$. This reconstruction assumes order three. For that order, 30° gives a divisor of 1, the golden angle gives 0.79360 and the lattice choice below gives 0.90895.

## A second way to avoid exact alignment

In PAL-M's M-RNBW-SHELL take $\eta=e^{i\pi/3}$ and $\pi_7=2+\eta$. Its two conjugate sixfold orbits have angular separation

$$
\gamma=2\arg(2+\eta)=2\arctan(\sqrt3/5)\simeq38.2132^\circ,\qquad
e^{i\gamma}=(3+5\eta)/7.
$$

Rotate the first orbit so one of its rays is zero. Keep those six probes and add one ray from the other orbit at $\gamma$. For a known baseline, no nonzero single harmonic of any positive integer order can hide at both zero and $\gamma$.

**Pencil proof.** Write $P_m=2\cdot7^m\cos(m\gamma)$. Addition of angles gives $P_0=2,\ P_1=11,\ P_{m+1}=11P_m-49P_{m-1}$. Thus $P_m\equiv11^m\pmod7$ for $m\ge1$. If $m\gamma$ were a multiple of $\pi$, $P_m=\pm2\cdot7^m$, impossible.

**If the level is unknown**, the full norm-7 shell can still look flat. In its original orientation all twelve readings of $\cos(6\theta)$ equal $-143/343$. Scaling to norm 28 repeats the directions. The norm-21 shell rotates them by 30° and reverses that particular signal. Norm 49 gives three especially useful points, $7,\ 3+5\eta,\ 8-5\eta$. Their directions are $0,\gamma,-\gamma$. The proof above makes the three phases distinct modulo a full turn at every positive integer order. A sine cannot take one value at all three. These three probes can reject constancy exactly for a single harmonic even when the common level is unknown.

## If the largest possible order is known

Keep the six axes, add one probe, and specify one ripple $A\sin(m\theta+\phi)$ on a **known** baseline. Assume $1\le m\le M$, unknown phase and $A\ge A_0>0$. Maximize the smallest possible **largest absolute deviation** among the seven readings, divided by $A$.

For $K=\lfloor M/3\rfloor\ge1$, one optimal offset is **$60^\circ/(K+1)$** and the exact normalized guarantee is **$\sin(\pi/(2(K+1)))$**.

Only orders $m=3j$ can vanish on the original grid. All other orders already give at least $1/\sqrt2$ by the grid mean square. For order $3j$ the grid supplies the magnitude $|\sin\phi|$ and the new point supplies $|\sin(\phi+3j\gamma)|$. Write $x=3\gamma/\pi$ and let $\|s\|$ denote distance to the nearest integer. One of the two phases must be at least $\pi\|jx\|/2$ from its nearest zero. Centering them around the nearest zeros attains this bound.

The $K+1$ points $0,x,\ldots,Kx$ modulo one have a pair at distance at most $1/(K+1)$ by their circular gaps. Their index difference is a permitted $j$. Taking $x=1/(K+1)$ spaces the points evenly and attains the bound. Any coprime numerator works. For $M<3$ the six axes already exclude exact hiding.

| Cap $M$ | One optimal offset | Optimal margin | Golden 137.508° | Lattice 38.213° |
|---:|---:|---:|---:|---:|
| 3 | 30° | 0.707107 | 0.442471 | 0.539949 |
| 6 | 20° | 0.500000 | 0.442471 | 0.416910 |
| 12 | 12° | 0.309017 | 0.194492 | 0.139874 |
| 72 | 2.4° | 0.062791 | 0.004878 | 0.009040 |

The table minimizes over phase, unlike the phase-zero example. A design tuned to $K$ is exactly blind to order $3(K+1)$ at a suitable phase. For the golden angle $\alpha=\pi(3-\sqrt5)$, GOLD §6.3 gives the reason the order-72 reading is so weak. With $F_{12}=144$, $F_{10}=55$ and $\varphi=(1+\sqrt5)/2$,

$$
72\alpha/\pi=144\varphi^{-2}=55+\varphi^{-12}.
$$

The residual $\varphi^{-12}=161-72\sqrt5$ is precisely the earlier Room B example. The golden angle avoids exact alignment and still has very close returns.

Under [A's stipulated instrument law](../a/README.md), if **each** probe is allocated the same $J$, a guaranteed distinction from the known baseline requires $A_0\mu>2h/\sqrt J$, using the chosen layout's margin $\mu$. Equality allows a common midpoint. This comparison does not optimize unequal allocations or explain how measuring draws power from the fluid.

## CLEAN PEACHES replay

The [local board](ring.board.json) permits just $10,\ 10+\sin(3\theta),\ 10-\sin(3\theta)$. Six raw readings of 10 require zero extra bits to establish that the probes agree, one to report whether the circle is uniform and two to report its exact value at 30°. Add the sign relative to 10 at the golden angle, and every answer on this three-state board is fixed. These bits count extra messages, not joules. The extra measurement still needs an instrument.

Run from this folder with Python 3. The second command uses the built Rust reader.

```sh
python3 -B scout.py
python3 -B scout.py --rust /path/to/clean-peaches-reader
```

[The checker](scout.py) enumerates six norm shells, compares 256 recurrence steps with integer lattice multiplication, checks 901 trial offsets per cap, samples 2,048 phases at every permitted order for each layout, and checks every Rust label and decoded answer. The unbounded statements above are hand derivations. No fluid simulation or Lean verification is claimed here.

## Unresolved

The promise of one harmonic rules out cancellation between different frequencies. If several frequencies can coexist, which angular patterns and measurement errors can still be excluded? The separate radial and detector-coupling questions remain on the [board](../README.md).
