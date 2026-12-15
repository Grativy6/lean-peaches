# When the sixth layer speaks

[OpenAI math](../README.md) · [Offline experiment](index.html) · [Lean algebra](DoubleContact.lean) · [Integer control](check_layers.py) · [The one-layer question](../../examples/spectral/README.md) · [Source edition](source.json)

15 December 2026 · Christopher Daniel Pang with Hearthline · Independent workshop extension

**Can two lists agree on every smaller group of measurements and disagree on the whole?** Yes. At 17 we can give a reader every valid way to hear five of the six layers. One distinction still survives only in the sixth.

We are comparing the paper’s **weighted pivot sums** for the same slots at a fixed place and base frequency. Each slot has a first layer and a second layer that can only be requested after its first. A reader gets the totals, not the original coordinates. All examples use zero local shift. The gain subtracts the same half-contact from both lists, so the differences below also apply to gains.

## Try 221 first

Each digit counts layers in one slot. For slots 0, 1, 2 at the prime 17, one unit is $\log(17)/289$ per unit of base mass. Each cell compares two lists of slopes.

| What the reader keeps | Rational signs | Algebraic conjugates |
|---|---:|---:|
| Any one slot, either depth | 0 / 0 | 0 / 0 |
| 220 | 68 / 68 | 68 / 68 |
| 202 or 022 | 4 / 4 | 4 / 4 |
| 221 | 72 / 70 | 72 / 72 |
| 212 or 122 | 40 / 38 | 40 / 40 |
| **222** | **76 / 72** | **76 / 75** |

For the first column, use **83,810, 167,331, ±289**. For the second, use **2·17⁴, 3·17⁴, 17⁴α** with two choices for α specified below. Both comparisons preserve ordinary Euclidean heights at each position.

The [older example](https://github.com/Grativy6/lean-peaches/blob/33ddc3173f3ac2f9424f11b9a018b50528fb42b7/examples/spectral/README.md) used **306, 595, ±17**. Keeping those slopes and doubling the layers fails. In slots 0 and 2 the differences from 306 have valuations 2 and 1 in powers of 17. The second slot in that pair gets two readings at the smaller of the depth and 2. The scores are already 4 and 2. We had to move the sign deeper.

## What exactly is sharp?

Fix a prime $p$, the place above it, base frequency, common initial lattice and $k+1$ slots $s_0<\dots<s_k$ with $k\ge1$. Let $U=p^{-s_k}\log p$.

| Shared observations | Largest possible difference in the full sum |
|---|---:|
| All proper groups of whole slots | $4U$ |
| All proper profiles of ordered layers | $U$ |

These upper bounds hold for any common shifts in the paper’s setup. The examples attain them at zero shift. The second row still holds if the reader gets only the full profiles missing one top layer **and their pairwise intersections**. The witnesses use one fixed place. No statement here improves the global constants of Theorem 2.1.

### Upper bounds

Use [the paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf#page=10), §2.2, [order independence](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L938-L954) and [the proof of (2.7)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1098-L1118). Choose the last slot and any earlier slot. Make two panels, each omitting one of these slots. For the second question, omit only its top layer. Their intersection and both panels are known.

Process the intersection first, then the exclusive earlier layers, then the exclusive last layers. Relative to testing the last layers after just the intersection, the extra constraints can only raise each pivot. Multiply a minimizing column by one earlier kernel factor per omitted earlier layer. All previous zeros survive, and at the earlier slot this raises the order of vanishing by the required amount. Each later pivot pays at most $U$ per additional earlier factor by [(2.5)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L898-L914). This works when a shared first layer is already present. The total therefore lies between the two panel sums minus their intersection and that same number plus $2·2U$ or $1·1U$. The endpoint examples below show these widths cannot be decreased uniformly.

## Why a column can carry two layers

Use [the paper’s generators and input convention](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L736-L807). Write $A=A_{\rm inf}$ and work **integrally** in $R_j=A/(\xi_{s_j}^2)$. Write $z$ for the image of $\xi_{s_j}$ in that quotient. Reduction $\theta$ has kernel $(z)$, and the annihilator of $z$ is also $(z)$ by cancellation in the domain $A$. The quotient modulo $z$ is $\mathcal O_{\mathbf C_p}$. Multiplication by $p$ is injective in $R_j$. To see this, reduce a putative zero product modulo $z$, then cancel in the second layer as well. This also embeds $R_j$ in the paper's localized two-layer quotient.

For $i<j$, let $q=p^{s_j-s_i}\ge2$. The compatible Frobenius generators give the exact identity

$$
\xi_{s_i}=p-(p-\xi_{s_j})^q.
$$

Modulo $z^2$ this becomes

$$
p\big(1-p^{q-1}+q p^{q-2}z\big).
$$

The parenthesis is a unit. Its reduction is $1-p^{q-1}$ and the remaining correction squares to zero. **Every earlier layer therefore contributes a factor of $p$ times a unit in the entire later quotient**, including at $p=2$. Merely computing its value after setting $z=0$ would miss the point of this step.

### Aligning the reference list

Put $m=2k$. Suppose all first-list slopes in their own two-layer quotients are the same common lift $x$ plus multiples of $p^m$. There is one $F\in A$ realizing this list in all those quotients. Subtract $x$ and interpolate. Lift the first divided target, multiply back by $p^m$, and subtract this from all the targets. At every later slot divide the residual by the image of $\xi_{s_0}^2$, which removes two powers of $p$. Recurse on the remaining slots. Multiply the correction back by $\xi_{s_0}^2$ to preserve the first target. The induction ends with surjectivity at one slot. This is [interpolation](https://github.com/Grativy6/lean-peaches/blob/33ddc3173f3ac2f9424f11b9a018b50528fb42b7/examples/spectral/Contact.lean#L44-L72) with $p^2$ as the common factor. The quotients can all be identified by Frobenius.

Use the invertible change of columns $(a,b)\mapsto(a+Fb,b)$. For the first list each row now sees only the first coordinate. The second list changes only the final row. A prefix of $h_i\in\{0,1,2\}$ layers at an earlier slot makes the first coordinate divisible by $\xi_{s_i}^{h_i}$. The intersection is the product. In increasing order all previous factors are regular in the next quotient, so they can be cancelled. This argument also works modulo a single generator for length-one prefixes.

With $r=\sum_{i<k}h_i$ earlier layers, the first coordinate at the last slot ranges over $p^rR_k$. The other coordinate remains free. If the last slope moves by $\delta$, the last image becomes

$$p^rR_k+\delta R_k.$$

A principal image $p^aR_k$ contributes exponent $a$ to **each** layer read. The first projection has image $p^a\mathcal O$. Asking that it vanish forces its coefficient into $(z)$, so division by $z$ gives the same ideal again. Both minima are attained.

## Four units when a whole slot is absent

For odd $p$ take $x=p^{m-2}$, earlier integer slopes $t_i=x+(i+1)p^m$ and last alternatives $\pm x$. Their difference is a unit times $p^{m-2}$. The two output exponents are each $r$ on the reference and each $\min(r,m-2)$ on the other. If any earlier slot is absent, $r\le m-2$. If the last slot is absent, nothing changed. With all slots full, both last layers lose two powers. This realizes $4U$.

At $p=2$ and $k\ge2$, use $x=2^{m-3}$ to absorb the extra factor in $-2x$. At $p=2,k=1$ take $[1:4]$ first and compare $[1:0]$ with $[0:1]$ last. The two affine values 4 and 0 align by interpolation. With the vertical alternative the second coordinate is unconstrained, so both last pivots cost zero. The two singletons have the same cost in either version.

For the three-slot case at 17 the reference score at profile $(a,b,c)$ is $17ab+(a+b)c$. Replacing the final count of earlier layers by $\min(a+b,2)$ gives the other rational score.

### Optional global realization of the rational example

For consecutive slots choose $I=[1,1+1/(2p^k))$, order two on $p^iI$, and zero elsewhere. Over the rationals with the identity Euclidean metric, put total flag weight $R(a)$ on $[0:1]$ at a different prime, zero elsewhere. Take the reversed coordinate basis there. Use the affine sign family. The stability and isolation argument from [the one-layer example](https://github.com/Grativy6/lean-peaches/blob/33ddc3173f3ac2f9424f11b9a018b50528fb42b7/examples/spectral/README.md#realizing-the-example-with-stable-global-data) applies again. The flag has half the mass. Another prime cannot link two marked frequencies. A sign change at an isolated slot is an integral diagonal change preserving either coordinate lattice. All marks are rational and distinct in each list, with identical equality and reflection patterns. Thus the two right sides stay equal while the full left sides differ by $4R(I)U$. This global statement concerns the affine sign family.

## One unit when only one layer is absent

We want the extra term to vanish on the first projection and appear only after dividing by $z$. Use the same $m=2k$ and the reference center zero. Earlier slopes are $(i+2)p^m$. At the last slot take $p^m$ times either an integral constant in $\mathbf Q_p$ (for example 1) or an algebraic root $\alpha$ with

$$\alpha^p=u,\qquad u\in\mathbf Z_p,\qquad u\equiv1+p\pmod{p^2}.$$

One universal choice is $u=1+p$. Below we also match ordinary heights at 17. Always use a finite Galois field containing the chosen algebraic numbers and work at the chosen place.

Transport the final slot to $\theta$ by Frobenius. Let $B$ be a multiplicative bracket of $\alpha$. It is a unit and $V=(u-B^p)/\xi$ is integral. In fact $V$ is a **unit**. To see this, reduce Witt vectors to the Witt ring of the tilt residue field. The bracket $B$ maps to 1, since $\bar\alpha^p=1$ in a field of characteristic $p$. The bracket of $p$ maps to 0, hence $\xi$ maps to $p$. In that Witt ring $p\bar V=u-1$, so $\bar V$ has first coordinate 1. Equivalently use length two and $p=\mathrm V\mathrm F$ as an operator (Verschiebung after Frobenius), as in [Hesselholt, Lemmas 8 and 12](https://math.mit.edu/~larsh/papers/s03/wittsurvey.pdf#page=8). The first Witt coordinate detects units in $A$. In particular the quotient has nonzero residue.

In the quotient with $p$ inverted the prescribed algebraic lift is exactly

$$\widetilde\alpha=B+\xi\frac{V}{pB^{p-1}}\pmod{\xi^2}.$$

Its reduction is $\alpha$ and expanding the $p$th power gives $u$. Uniqueness follows from the [separable lifting step](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L922-L936). Multiplication by $p^m$ restores integrality. Relative to the aligned last slope, the displacement thus has the form

$$\delta=p^m w+z p^{m-1}v,\qquad v\in R_k^\times.$$

For $r\le m-1$ the entire displacement is absorbed in $p^rR_k$. For $r=m$ the new image is

$$p^mR_k+z p^{m-1}R_k.$$

Its first exponent is still $m$. On the kernel of that projection the second exponent is $m-1$. Indeed if $p^m b+z p^{m-1}c$ has zero first projection then $b$ is a multiple of $z$. After dividing by $z$ the second image is exactly $p^{m-1}\mathcal O$, attained by $b=0,c=1$. This proves agreement on **every proper legal profile**, with a loss of exactly $U$ on the full one, for any prime and any number of slots at least two.

### Same ordinary heights at 17

Here is a way to rule out a shortcut through the height. Choose the final factors to be two roots of

$$X^{34}+272X^{17}-18.$$

This polynomial is Eisenstein at 2, hence all its roots are conjugate. Multiplying by $17^m$ preserves conjugacy. The ordinary Euclidean heights of the last marks therefore agree.

Put $f(Y)=Y^2+272Y-18$. At $-1$ and $18$ the values are $-17^2$ and $18·17^2$, with both derivatives units at 17. Hensel lifting gives roots $u_0\equiv-1$ and $u_1\equiv18$ modulo $17^2$. For $u_0$, the polynomial

$$\frac{(-1+17T)^{17}-u_0}{17^2}$$

has integral coefficients and reduces to $T$ plus a constant modulo 17. It has a simple root and lifts, so one seventeenth root of $u_0$ lies in $\mathbf Z_{17}$. Use this as the reference factor. A seventeenth root of $u_1$ supplies the other branch. They can be chosen together at one place of a splitting field. The comparison uses that **one fixed place**. Globally summing all conjugate places could erase this distinction. No global separation is inferred for the conjugate example.

## One layer at the prime 2

The original [one-layer sign experiment](../../examples/spectral/index.html) loses its distinction at 2. With at least three slots one can restore it by moving the center from $2^{k-1}$ to $2^{k-2}$. Add distinct multiples of $2^k$ to the center at earlier slots, then compare both signs of the center at the end. The displacement now has valuation $k-1$, as required. With two slots, compare $[1:0]$ and $[0:1]$ after $[1:2]$. The first alternative aligns and the second coordinate is free in the vertical alternative. [AtTwo.lean](AtTwo.lean) checks the adjusted algebra and vertical surjectivity.

## What can be replayed?

- [DoubleContact.lean](DoubleContact.lean) proves the quotient contact calculation, permitted cancellation, common shear, output ideals, extraction of both layer images, square-zero power expansion, numerical congruences and the 27 normalized score comparisons. Leanchecker replayed the file and its [Lean PEACHES dependency](https://github.com/Grativy6/lean-peaches/blob/33ddc3173f3ac2f9424f11b9a018b50528fb42b7/examples/spectral/Contact.lean). The audit covers 17 new declarations plus the earlier interpolation theorem. The ring properties are explicit hypotheses. The identified period-ring model, Hensel applications, conversion to valuations and upper bound are written mathematics.
- [check_layers.py](check_layers.py) computes both layers by integer columns for a truncated product. The first valuation comes from the gcd of first coordinates and the sum of both valuations from the gcd of the two-row minors. Units are removed using the argument above. It compares 26,136 profile pairs in 120 parameter choices and lifts the two quadratic roots through $17^{12}$. This checks arithmetic after the reduction, independently of the display formula.
- [The experiment](index.html) is a single offline file. The page was compared against the arithmetic checker at all 54 settings. Neither lookup nor browser interaction runs Lean.

From the Lean PEACHES root run the following. Python 3.10+ suffices for the first two commands. The final command uses the [separate Mathlib environment](../README.md#replay-with-mathlib).

~~~sh
python3 -B examples/spectral/check.py
python3 -B openai-math/spectral-height/check_layers.py
python3 -B openai-math/spectral-height/replay.py
~~~

## Unresolved

For three layers at consecutive slots over 2, the earlier generator becomes $2-(2-z)^2=-2+4z-z^2$ modulo $z^3$. The last coefficient prevents the factor-of-two argument used above. Does a different construction still reach the nine-contact upper bound?
