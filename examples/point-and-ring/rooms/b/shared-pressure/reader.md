# What one bit buys

[Try the two questions](try.html) · [Measurements](README.md) · [Proof of the bound](loss.md) · [Witnesses](seven.md)

## One question on every possible record

Let $F$ be the observed mixture, $B=G_2$ the reference, $H=F-B$. Write $P_s(F)=\tfrac12\int_0^\infty F(s,q)^2dq$ for the pressure reading and $I_{u,v}(F)=\int_u^v F(t,0)dt$ for the signed turn. A delta subtracts the reference value. Keep $D(s)=P_s(H)$ separate from $\Delta P_s$.

For each clock $s$ the [five readings](../pressure-fork/balance.md) give
$$
 \Phi_s=2\Delta P_0+8\Delta P_1-2(1+s)^2\Delta P_s
 +\Delta I_{3,1+2s}-\Delta I_{0,s}.
$$
Take $M=(83/2)\Phi_{5/4}-\Phi_2$. After collecting shared readings,
$$
 \begin{aligned}
 M={}&81\Delta P_0+324\Delta P_1-\tfrac{6723}{16}\Delta P_{5/4}
       +18\Delta P_2\\
    &+\tfrac{83}{2}(\Delta I_{3,7/2}-\Delta I_{0,5/4})
        +\Delta I_{0,2}-\Delta I_{3,5}.
 \end{aligned}
$$
[Joining.lean](Joining.lean) gives $M\ge (45/16)D(5/4)\ge (45/16)D(3)\ge0$. A nonpositive value therefore forces zero discrepancy and the full reference velocity history. Conversely the reference gives zero.

To avoid even the weighted sum, ask whether **each signed summand is nonpositive**. A yes forces the reference by the same bound. The reference passes every comparison. Hence the answer to this one question exactly decodes whether the flow equals the reference. [Reader.lean](Reader.lean) checks both decoders on the whole model, including the center value by continuity.

An observer with the readings can send the comparison result in one bit. With two observers, each can send one bit indicating whether their five tests passed, using the directions in the [table](README.md). Both must pass. Either observer alone can be fooled even by **exact equality** on their five readings.

This setting realizes the strict exact synergy in [the Abstract Loops](MAP.md) for the question “Is this the reference?” We identify one particular flow when the answer is yes. There is no promise that two flows giving a no can be distinguished.

## A different question on the same data

Keep the question “Are all fastest radii in $(1,3)$ at time 3?” distinct. In the [construction](seven.md), altering one reading by a suitable nonzero amount produces a pair of identical eight-number reports with opposite answers. This remains true for arbitrarily small alterations. The family of examples uses unboundedly many terms as the desired distance grows.

[The finite table](eight.json) has one reference and a near and far witness for each of eight possible altered readings. Each pair shares the comparison string and even its full numerical record. The strings are in the order $P_0,P_1,P_{5/4},P_2,I_{0,5/4},I_{3,7/2},I_{0,2},I_{3,5}$. A Y means the directional test passed.

| Comparisons already available | Is this the reference? | Inside the band? | Which of reference, near or far? |
|---|---:|---:|---:|
| All eight | 0 bits | 1 bit | 1 bit |
| Any proper subset | 1 bit | 1 bit | 2 bits |

These are **extra fixed-width bits** on the 17 witnesses. Within each visible string count the possible answers and take the largest count. With all comparisons a single N means near or far. Hide that comparison and both witnesses join the reference under the same string. A receiver can reuse labels between different strings. The additional bit for location needs a source that knows the answer independently. No arithmetic on these identical numbers can supply it.

Python checks every subset. The CLEAN PEACHES Rust reader checks all eight comparisons together and each single withdrawal. For the two witnesses differing from the reference at pressure time zero, it sends identical packets for the reference question and distinct packets for location, with successful local decoding. The table records consequences of the hand proof. It does not store approximate profiles.

## A sufficient tolerance with 42 starting widths

Allow an unfavorable error up to $\rho$ times each positive reference reading, in the indicated direction. For example $P_0(F)\le(1+\rho)/32$ and $P_{5/4}(F)\ge(1-\rho)\,2/729$. These are inequalities on **true** readings, with exact times. Independent instrument uncertainty would need to fit into that allowance.

Summing the eight individual bounds and using the lower bound above gives
$$
 M\le\tfrac{6457}{576}\rho,\qquad D(3)\le\tfrac{6457}{1620}\rho.
$$
If $F$ has at most 42 starting widths, $H$ uses at most 43. The [finite span estimate](../pressure-rank/bound.md) gives $qH(3,q)^2\le86D(3)$. For $\rho=10^{-8}$,
$$
 86D(3)\le86\cdot\tfrac{6457}{162000000000}
 < \tfrac{0.0985^2}{1024e}.
$$
The reference peak at radius 2 has squared speed $1/(1024e)$. Beyond the open band its speed is at most 0.803 times the peak, by the [margin estimate](../../../total/BandMargin.lean). The two possible speed errors add to strictly less than the gap. Thus radius 2 beats every exterior radius and every maximum is inside the band. This argument allows the peak to move. The Lean result is `RingLab.SharedPressure.forty_two`.

## Unresolved

How much tolerance is possible at a given number of starting widths? The example gives a sufficient bound without optimizing either the clock choice or the conversion from pressure to speed.
