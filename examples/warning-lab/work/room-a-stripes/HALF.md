# A binary test through half the multiplier range

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the digits](edges.html) · [Try five extra bits](half.html) · [Earlier square law](SQUARE-LAW.md) · [Proof routes](MAP.md) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-half-range).

Append m zeros in binary to a positive multiplier t. The resulting number and the very next number are the two allowances \(k=2^mt+b,\ b=0,1\). Each is full if \(k!\sum_{j=0}^k\binom Xj\) has exactly k distinct roots in the 2-adic integers. A multiplier fails if either allowance falls short. It counts once.

**General theorem in Lean.** For \(m\ge28\) put \(p=\lfloor\log_2m\rfloor,\ c=2^p,\ T=2^{m-1}\). Among \(1\le t\le T\) at most
\[
                          \frac{4(c-1)(c-2)}3
\]
can fail. Every multiple of \(2^{\lfloor p/2\rfloor}\) is full on both sides. The first \(B=2^{m-p}\) multipliers were already guaranteed full. There is now also a full interval at the far end, including both endpoints,
\[
                  T-B+G\le t\le T,\qquad G=2^{m+p-c}\le B/256 .
\]

| Appended zeros m | Through T | Maximum failures | Always full at multiples of | Last interval begins at |
| ---: | ---: | ---: | ---: | ---: |
| 28 | \(2^{27}\) | 280 | 4 | \(2^{27}-2^{24}+2^{16}\) |
| 91 | \(2^{90}\) | 5,208 | 8 | \(2^{90}-2^{85}+2^{33}\) |
| 511 | \(2^{510}\) | 86,360 | 16 | \(2^{510}-2^{503}+2^{263}\) |
| 512 | \(2^{511}\) | 347,480 | 16 | \(2^{511}-2^{503}+2^9\) |
| 1,045 | \(2^{1044}\) | 1,394,008 | 32 | \(2^{1044}-2^{1035}+2^{31}\) |

**Finite computation.** Two implementations found **zero failures** for every m from 28 through 511 over this entire range of t, four times the previous finite range. Their last possible address needed five more bits to exclude. A separate example at \(m=1045\) passes six extra checks and fails the seventh. That example covers one multiplier. It rules out treating five as a universal cutoff.

## How to check a multiplier by hand

For each \(s=2,\ldots,p\) split the binary digits of t at the low \(m-s\) bits. Call the upper part w and the low part u. Write \(B_s=2^{m-s}\), so \(t=B_sw+u\). A loss requires some s satisfying **all** of
\[
 \begin{gathered}
  0<w<2^{s-1},\qquad 0<u<B_s/2,\qquad u<2^{m+s-2^s},\\
  2+2r\le s,\qquad 2^{2r}\mid w,\qquad r=v_2(t).
 \end{gathered}                                                    \tag{1}
\]
If every split fails a test, both allowances are full. A surviving split asks for more information.

For example, take \(m=28,\ t=3\cdot2^{24}+2=50,331,650\). At \(s=2\) the upper part is zero. At \(s=3\) the low part is already past halfway. At \(s=4\) the offset is just two, but the upper part is binary 11. The single trailing zero in t would require two in the upper part. This rules out every split. Change the 3 to 4 and the upper part becomes binary 100. Now this last split passes. The [finite check](half.html) goes further and settles this second case too.

## Why the sample sets the scale

Names below are in `Stripes.SquareTest`. The proof works for \(2\le q\le p\) through \(T_q=2^{m-q+1}\). The table uses \(q=2\). All comparisons count distinct roots of the whole polynomial.

A loss supplies [a trace](SquareTrace.lean) with sample \(2^q\le i<2^{p+1}\), address a and positive z and u such that
\[
  t=2^{m-p}z+u,\qquad S(a-i)=2^{m+i}u,\quad
  2^i u<St,\qquad S=1+bi.
\]
The [old coefficient](SQUARE-LAW.md#the-square-law-in-lean) uses the sum through \(J_*=2^{p+3}-2\) and the leading scale \(2^p\). Now take \(s=\lfloor\log_2 i\rfloor\). Keep the same sum and replace only the leading factor by \(2^s\). Write D for this [rescaled coefficient](SampleBlock.lean), called `priceAt p s b i` in Lean.

1. The three coefficient estimates still work at s. In particular D has odd reduced denominator. The weaker square law at precision \(m-3p-10\) already shows \(2^{p-s}\mid z\), since the old coefficient equals \(2^{p-s}D\) and \(m-3p-10\ge p-s\). Thus \(z=2^{p-s}w\). The repeated blocks visible at small samples are forced.
2. In the [regular sum](SampleScale.lean) the denominator cost at j is bounded by \(\lfloor\log_2\max(i,j)\rfloor\) for \(j\ne i\). For \(j>i\), the bound \(3\lfloor\log_2 j\rfloor\le j+2\) pays the additional denominator costs. For \(j<i\), those costs are at most s apiece. Also \(i-v_2(S)\ge2^s\), so \(v_2(a-i)\ge m+2^s\). The regular remainder has order at least \(2m-s\) even at \(s=2\). The special product remainder has order at least \(2m-2s\).
3. Apply the [same exact identity](SquareBalance.lean) with the new block and scale. [Trace.local_square](SampleBlock.lean) gives
\[
                       t=B_sw+u,\qquad Du^2\equiv w\pmod {B_s}.       \tag{2}
\]
Since \(u>0\) and \(t\le T_q\), we have \(0<w<2^{s-q+1}\). No condition of the form \(2p\le i\) is needed now.

## Why there is only one multiplier per label

At small samples u can look too large for the previous uniqueness proof. Change the quantity being compared. [Trace.read_address](SampleAddress.lean) gives a positive integer
\[
             y=(a-i)/2^{m+2^s},\qquad
             u=\frac{S\,2^{2^s}}{2^i}y .
\]
Because \(a-i<2^m t\), we have \(y<2^{m-2s-1}\) using \(2^s\ge 2s\). Substitute this expression for u into (2). The new coefficient is rational, which [same_target](SquareTarget.lean) permits.

Two such y values have sum below \(2^{m-2s}\). Write \(d=v_2(w)\). Since \(d\le s-q<s\), we have \(m-2s+d<m-s\), exactly the space needed for uniqueness. The two y values must coincide. This determines u and then t.

For each s there are \(2^s\) samples and \(2^{s-q+1}-1\) block numbers per start. [Counting these labels](SampleCount.lean) gives at most
\[
             2\sum_{s=q}^{p}2^s(2^{s-q+1}-1)
\]
failed multipliers. The expression in the introduction is this sum at \(q=2\). Both even targets and even offsets are included.

## Why the binary test works

[SampleWindows](SampleWindows.lean) bounds u by
\[
                 2^{2^s}u\le2^iu<St\le2^{s+1}2^{m-1}.
\]
For \(s\ge3\) this gives \(u<B_s/4\). At \(s=2\), \(w=1\) and the decreasing ratio \((i+1)/2^i\) gives \(16u<5t=5(B_s+u)\), hence \(2u<B_s\). Thus u really is the low part of t. The square law then charges two trailing zeros of w per trailing zero of t. More precisely, if \(2^r\mid t\), then \(2^r\mid u\) as long as \(r\le m-s\), and (2) implies \(2^{2r}\mid w\) as long as \(2r\le m-s\). Applying this first at \(\min(r,s)\) forces \(r<s\), since w is positive and below \(2^{s-q+1}\). The full r is therefore permitted. This proves [digit_test](BlockDigits.lean), including \(q+2r\le s\).

Finally \(T_q\) is a multiple of every applicable \(B_s\). If \(s<p\), the last half of the last block of size \(B_s\) covers the last B positions just before \(T_q\), since \(B_s\ge2B\). At \(s=p\), the offset must be strictly below G. At the endpoint itself the offset is zero. [TerminalWindow](TerminalWindow.lean) proves the interval in the introduction for every \(T_q\). The uniform factor 256 follows from \(2^p\ge 2p+8\) for \(p\ge4\).

## Extra digits at the same address

The [half_test theorem](HalfMoment.lean) includes one further requirement. For a single choice of address a, **all** integers \(0\le e\le m\) must satisfy
\[
 v_2\left(\sum_{j=0}^{4m+e}\frac{(-2)^j\binom kj}{a-j}\right)\ \ge\ 2m+e.       \tag{3}
\]
Taking a new address at each e would weaken this claim. The [seed argument](EarlyDigits.lean) now starts one level farther out, with \(g=p+3\) and \(a\ge 2^{g+2}\). The [initial precision](SeedFloor.lean) pays for every cut because \(a\ge 2(3m+2m)\) and \(\log_2 k<2m\). The [truncation](SlideSeed.lean) then yields (3). The two original moment readings still come from this same seed.

## Finite evidence through 511 zeros

We took \(q=2\) and counted all labels \((m,b,i,w)\) at each width. The charge in (2) uses \(s=\lfloor\log_2 i\rfloor\). Write \(n=m-s\). The integer size test is
\[
                     (2^i-S)u < S\,w\,2^n .
\]
Integrality requires \(S\mid2^{m+i}u\). The resulting a is then determined. All these conditions, including (3), are necessary.

| Width m | Labels at one width | All tuples | Soluble squares | Short offsets | Whole addresses | Pass at e = 0 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 28–31 | 280 | 1,120 | 208 | 6 | 1 | 0 |
| 32–63 | 1,240 | 39,680 | 6,688 | 43 | 17 | 2 |
| 64–127 | 5,208 | 333,312 | 56,064 | 81 | 39 | 6 |
| 128–255 | 21,336 | 2,731,008 | 454,272 | 182 | 72 | 9 |
| 256–511 | 86,360 | 22,108,160 | 3,686,400 | 355 | 157 | 13 |
| **All** | | **25,213,280** | **4,203,632** | **667** | **286** | **30** |

* [The first search](half_search.py) evaluates the finite derivative sum with common denominators. With \(d=v_2(w)\), the order \(r=v_2(u)\) must satisfy \(2r+v_2(D)=d\). It tests that equality and the odd units modulo eight, lifts a square root one bit at a time and covers both signs modulo \(2^{n-d-1+r}\). It computes the initial sum with a forward binomial recurrence and odd denominators. [The extension](half_extra.py) continues each survivor one bit at a time using modular inverses.
* [The independent search](half_verify.py) evaluates the same finite coefficient by partial fractions, retaining the full cut. It uses a [Newton lift](band_verify.py) and all four odd representatives modulo \(2^{n-d}\). It sums by the backwards recurrence in [the square study](SQUARE-LAW.md#the-wider-finite-check). The two searches agree on all 1,944 coefficient residues, all short offsets, every whole address and every first failing step.
* Both searches take the maximum precision for each fixed p and reduce the lifted residues to each smaller width. No class is skipped. For two odd roots one of the sum and difference has order one, so their signs agree up to the last free bit. A [recorded order](../../receipt-archives/2026-12-22-room-a-stripes/half-search.json) of null means that the sum reached the requested precision. A further test is needed.

| Extra bits e | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Still possible | 30 | 16 | 7 | 2 | 1 | 0 |

The old [sample-19 cases](squares.html) disappear earlier in this search. There \(p=8,\ s=4,\ z=16\) and the new block is \(w=1\). The rescaled test requires \(m-4\) bits, while the earlier condition after division by 16 asked for \(m-12\). The common value 475 is too small even at \(m=485\).

## A counterexample to stopping at five

[Try the four selected widths](half.html). For each, choose \(b=1,\ i=7,\ s=2,\ w=1\). The short rational form of [the earlier identity](SQUARE-LAW.md#why-1975-returns) gives \(D\equiv-449/15\) at the required precision. The example calculation also uses the full finite sum. Take the unique positive u satisfying
\[
  15u<2^{m-2},\qquad 449u^2+15\equiv0\pmod {2^{m-2}}.
\]
Here \(t=2^{m-2}+u,\ k=1+2^mt,\ a=7+2^{m+4}u\). The [four-case record](../../receipt-archives/2026-12-22-room-a-stripes/half-seven.json) supplies the exact offsets, multipliers and addresses.

| m | Size-compatible labels at this t | Last e passed | First e failed | Order at failure | Required |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 41 | 9 | 0 | 1 | 82 | 83 |
| 79 | 6 | 3 | 4 | 161 | 162 |
| 316 | 9 | 4 | 5 | 636 | 637 |
| 1,045 | 9 | 6 | 7 | 2,096 | 2,097 |

[The check](half_seven.py) enumerates every sample on both starts at each chosen t. It computes the possible w directly from
\[
      (2^i-S)t/(2^i B_s)<w\le(t-1)/B_s
\]
and compares that enumeration with the binary quotient. Only the indicated label passes both the square and integrality. The first six extra steps at 1,045 therefore leave a candidate that the seventh rejects. Both neighbours at **that t** are full by the finite check. No root loss is claimed. This is a counterexample to the sufficiency of five extra steps for excluding all false candidates.

## Unresolved

We do not know whether any fixed number of additional bits suffices. Nor do we have a proof that every multiplier in the half range works at every width. The full sweep through 511 and the selected examples are finite evidence after the Lean implication. The bounds and the binary exclusions apply at every width from 28. The main room retains the separate question of actual hits.
