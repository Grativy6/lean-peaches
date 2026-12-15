# What a calibration history tells us

[Example](README.md) · [Choosing when to pay](clock.md) · [Evidence](MAP.md)

## The model

Keep the [two-wave angular test](../frame/README.md). At time $T$, the true angular profile is a free constant, arbitrary second harmonic and $(u\cos4\theta+v\sin4\theta)/2$, with $|u|\le W,\ |v|\ge V>0$. Point charges $j_i>0$ allow separate errors of magnitude $h/\sqrt{j_i}$. Given one common residual offset in $[-d,d]$, $d\in[0,\pi/8]$, the exact test is
$$
 M(d)=V\cos(4d)-W\sin(4d)>0,\qquad BM(d)^2>16h^2
$$
for available wave charge $B$. This prices all finite fixed layouts and arbitrary sign decoders. A larger uncertainty can already hide the sign. The calibration history may be used to choose a common correction and the layout before this one wave test.

Model the uncorrected angular offset by a real function $\delta$ with $|\delta(a)-\delta(b)|\le\omega |a-b|$, $\omega\ge0$. At time $T$ an existing bound $|\delta(T)|\le x$ is available. At $s_i\le T$ an external reference costing $R_i>0$ reports $y_i$, with $|\delta(s_i)-y_i|\le e_i=\sigma/\sqrt{R_i}$. The sensitivity $\sigma>0$ is constant. Errors may point either way. All reports refer to the same original coordinate system.

## Exact possible interval

For a consistent list of past measurements the possible final offsets form
$$
 [-x,x]\cap\bigcap_i
 [y_i-e_i-\omega(T-s_i),\,y_i+e_i+\omega(T-s_i)].
$$
Necessity follows by adding the errors. Conversely take a proposed endpoint $d$ in the intersection and any path realizing the past data. Clamp that path at time $s$ to $[d-\omega|T-s|,d+\omega|T-s|]$. Taking a minimum or maximum of functions with the same drift bound retains the bound. At every old report the clamping interval meets the recorded interval, so clamping a feasible value stays feasible. At $T$ the clamped value is $d$. [History.endpoint](History.lean) proves both directions.

In time order the interval and timestamp are enough for the next update. Any point in the enlarged interval can be reached by a straight segment from some previously possible value. Intersect with the next reading. If empty, the record has failed its consistency check. Otherwise the midpoint gives an optimal common correction. This describes a deterministic reachable set. It does not infer a probability distribution.

### A worked pair

At times 0 and ½ use angular error radii 1° and 1½°, allowing drift of 1° per time unit. Test at time 1, with a prior ±6°. The reports −1½° and +1½° can come from true offsets −½° and 0°. The final interval is $[-½°,½°]$, including both endpoints. Two reports of zero would allow $[-2°,2°]$. The unit wave price is then about 17.20 or 22.09 respectively. The comparison uses the same remaining wave budget after the two purchases.

## Worst-case reduction

When every calibration report is zero, the entire interval with radius
$$
 d_*=\min\left(x,\min_i(e_i+\omega(T-s_i))\right)
$$
is reachable. For no purchases use $x$. Every other consistent record has width at most $2d_*$, so this is the largest uncertainty after recentering. The zero reports are possible even for a deterministic adaptive calibration procedure, by following the zero path. Each endpoint needed by an adversary has a history with all those same reports. The terminal wave readings do not change which past questions were asked.

With exponential leakage $\lambda$, a reference purchase $R_i$ at $s_i$ reduces the time-$T$ charge by $C_i=e^{-\lambda(T-s_i)}R_i$. Let $J_\lambda(s)$ be the battery with no purchases. Every physically affordable purchase individually obeys $R_i\le J_\lambda(s_i)$. All the prefix spending constraints are needed for a real multipurchase schedule. The following argument uses just these weaker individual bounds.

Take the policy branch with all reports zero. If the prior supplies the smallest radius, remove every purchase. Otherwise retain only a purchase attaining the minimum. Its original time and price are individually affordable. This preserves or improves the guaranteed radius after recentering and frees all the other debits. Thus if any finite strategy always succeeds, one preselected purchase or the prior suffices. Conversely either is an allowed strategy. [OneReading.reduce](OneReading.lean) checks the radius and budget step on the worst branch. The argument about adaptive histories uses [the endpoint proof](History.lean). This claim concerns a fixed final time and no earlier wave observations.

## Why the old gap survives

Write $a=e^{-\lambda(T-s)}$. A single funded purchase leaves
$$
 J_\lambda(T)-aR=a(J_\lambda(s)-R)+
 \int_s^T e^{-\lambda(T-u)}P(u)\,du
 \ \le\ J_0(T)-R.
$$
The inequality uses $P\ge0,\lambda\ge0,\ R\le J_\lambda(s)$. A lossless instrument can therefore afford the same reference at $T$, eliminating the drift term and leaving at least as much for the wave. That proves the implication for fixed sensitivity. In particular the [earlier failed middle reading](../timing/BoardWindows.lean) stays impossible at its original parameters, even if earlier purchases and leakage are allowed. [Lean check](OneReading.lean)
