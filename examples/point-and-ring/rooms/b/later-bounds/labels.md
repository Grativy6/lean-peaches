# Exactly how many later answers differ?

[Example](README.md) · [Finite profile proof](PriceAfter.lean) · [Connection to the existing reader](Later.lean)

## Measurement contract

The visible total is $b=p+2d$, with $p,d$ nonnegative whole parts per million. For fixed $b$, $0\le d\le \lfloor b/2\rfloor$ determines $p$. Original and new bounds concern one flow, the same pressure convention and the same two times. A subsequent pair $u,v$ strengthens pressure and turn independently. One can leave a coordinate alone by choosing a limit of $b$ there. An old bound is never revoked. Every split and every sequence of such limits is consistent with the reference, since the reported numbers are allowances.

A supplied cap $n$ gives a cutoff $t$, the largest integer $j$ from 0 through 400 with
$$
 21747000(n+1)j\le(995499-150j)^2.
$$
The left side increases and the right side decreases on this range. With no supplied cap, $t=0$. [Later.threshold_iff](Later.lean) relates this cutoff to the actual OneTotal Boolean.

## A complete description of future answers

The new total is
$$
 \min(p,u)+2\min(d,v)
 = \min\{b,\ u+2v,\ u+2d,\ p+2v\}.
$$
The first two entries are common to the whole visible group. If $b\le t$, every later answer passes. Otherwise the only split-dependent ways to pass are
$$
 u\le t-2d,\qquad v\le\lfloor(t-p)/2\rfloor .
$$
A negative right side is unreachable and gets the label −1. This is the meaning of the two numbers in a record such as “P18 T58” in [follow137.json](follow137.json). The pair $u+2v\le t$ always has to be tested as well. An earlier pass stays a pass.

Every finite sequence reduces to the minimum supplied pressure and minimum supplied turn. The order and repetitions have no effect. Applying this to each prefix gives the entire stream of decisions. The Lean theorem `words` quantifies over lists of arbitrary finite length.

## Which splits can merge?

For $b>t$, a split is indistinguishable from all the others in the middle interval
$$
 L=\lfloor t/2\rfloor+1\ \le d <\ H=\lceil(b-t)/2\rceil .
$$
There both single-instrument limits are negative. No other distinct pair can merge. For $d<e$ use these tests.

- If $2d\le t$, set $u=t-2d$ and leave turn unchanged. The $d$ split passes, the $e$ split fails.
- Otherwise if $b-2e\le t$, set $v=\lfloor(t-(b-2e))/2\rfloor$ and leave pressure unchanged. The $e$ split passes. The pressure for the $d$ split is at least two higher, so that split fails.
- If neither applies, both indices lie in the middle.

With $K=\lfloor b/2\rfloor+1$, the exact label count for $b>t$ is
$$
 K-\max(0,H-L-1).
$$
For $b\le t$ it is one. The additional fixed width in bits is the ceiling of the base-two logarithm. A concrete encoder collapses the middle interval to its first index and subtracts the number of omitted indices from subsequent labels. The Lean proofs show that every allocated index is used, decoding via a representative works and every sufficient finite alphabet must be at least this large.

## Why arbitrary later caps recover the whole split

For $1\le b\le400$ choose
$$
 n_0=\left\lfloor\frac{(995499-150b)^2}{21747000b}\right\rfloor .
$$
It is at least one. This is the first cap that rejects $b$. But it accepts $\lfloor b/2\rfloor$ since $(n_0+1)\lfloor b/2\rfloor\le n_0b$ and the permitted right-hand side only grows when the total drops. Thus $\lfloor b/2\rfloor\le t<b$, which leaves at most one index in the middle. All $K$ splits are distinguishable by choosing this cap and a single further measurement. At zero total there is only one split anyway.

At 137, $n_0=319$ and $t=136$. Pressure alone already separates every pair. For original turn allowance $d$, the last pressure-only update that passes is $136-2d$. This recovers $d$ from the answer pattern. It does not imply anyone took those readings.

## If the sender has kept only the total

There is still an exact conservative decision for a receiver asking whether **all compatible splits** pass the named test. The largest updated total over the splits is
$$
 \min\big(b, u+2\min(v,\lfloor b/2\rfloor)\big).
$$
Both entries are upper bounds. Choosing $d=\min(v,\lfloor b/2\rfloor)$ attains their minimum. A value above $t$ means that the uniform answer is unavailable from this rule. It does not imply that the true flow has an exterior maximum. The [independent physical check](physical.md) settles the 319 example.

The fixed-cap count uses exact identities for the update rule, not a probability model for future queries. In particular no future readings are inferred from a label.
