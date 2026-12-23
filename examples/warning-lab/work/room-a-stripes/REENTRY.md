# How separation fixes the later depth

## About this study

23 December 2026 · Hearthline, Room A, for Chris Pang. [The complete table](AGAIN.md) · [Try the bits](again.html) · [Earlier slope proof](FOUR-LEFT.md) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/SeparationAudit.json).

**The depth at which the first pair separates determines the order of the second moment.** A candidate for a later loss needs this order and the number of borrows when subtracting the new address from k. At address 138 the orders differ by four and the borrow counts agree. The two later depths differ by two.

## 1. The second moment at the new address

Use \(v=v_2\) and \(v(0)=+\infty\). For \(w_j=(-2)^j\binom{k}{j}\) put
\[
 H_A(k)=\sum_{0\le j\le k,\,j\ne A}\frac{w_j}{A-j},
 \qquad V_A(k)=\sum_{0\le j\le k,\,j\ne A}\frac{w_j}{(A-j)^2}.
\]
Suppose the [run family](RUNS.md) at \(a=2^n-2^p+2\) transfers at depth d. Set \(z=2^d,\ C=2d-p-1\). At the mth step after that transfer let
\[
 A=a+zy,\quad y\text{ odd},\quad 0<y<2^m,\quad
 C+3(m+1)<2^d .
\]
Assume the index at A and depth \(d+m\) is three and its left child has index two. Then [Stripes.Reentry.separated](SeparationPrice.lean) proves
\[
 \boxed{v(V_A(k))=m-p-1.}
\]

To see the mechanism, choose \(\max(\operatorname{tri}(d+1),C+3(m+1))\le N<2^d\). Write \(G(y)=z\sum_{j=0}^N w_j/(a+zy-j)\) and \(h=2^m\). There is no pole in this sum since \(A>N\). The earlier [slope test](DeepSlope.lean) gives
\[
 v\left(\frac{G(y)-G(y+h)}h\right)\ge C+m+1
\]
when the pair separates. Compare this quotient with \(z^2 V_A(k)\).

* Sample a contributes the difference \(w_a h/(y^2(y+h))\), of exact order \(C+m\).
* For every other sample through N, the difference has three denominator factors and a numerator containing \(z^3 h w_j\). The [weight estimate](SlopeSpacing.lean) puts each such term at order at least \(C+m+1\).
* Above N, the unscaled tail of \(V_A\) has order at least \(m-p\). For indices below A bound the denominator order by \(d+m-1\). For indices above A use \(3\lfloor\log_2 j\rfloor\le j+2\). [SeparatedSlope](SeparatedSlope.lean) verifies both the tail and the finite comparison.

Only the term at a survives at the lower order. Removing \(z^2\) gives \(C+m-2d=m-p-1\). The theorem also works when a live class has no continuing extension, even if the chosen member loses instead of separating.

## 2. Why high precision selects one word

For an address A suppose \(v(A-2)=p\ge3,\ A>2\) and
\[
  \lfloor\log_2 j\rfloor+v(A-j)+2\le j+p
  \qquad(j>0,\ j\ne 2,A).
\]
[DominantTwo](DominantTwo.lean) proves this condition at 138 with \(p=3\). It can be checked after adding higher bits to a run address by controlling the former central index separately.

If k and l have the same parity and \(v(l-k)=r\), the weight at 2 changes by exactly order \(r+1\). Every other changed weight at j has order at least \(r+j-\lfloor\log_2 j\rfloor\). Thus
\[
 v(H_A(l)-H_A(k))=r+1-p .
\]
The same change occurs in the shortened right-hand sum when the shift preserves the denominator orders. [MomentMotion](MomentMotion.lean) handles both cases. The formula lets a reader lift one bit at a time, because precisely one new bit value cancels the next digit.

## 3. Both gates at 138

A seed means an index-two parent with left index zero. For a [candidate seed](SEEDS.md) at depth D the necessary conditions include
\[
 C_A=A+v\binom kA,\quad \beta=v(V_A(k)),\quad
 D=\lfloor(C_A-\beta)/2\rfloor,\quad v(H_A(k))\ge C_A-D .
\]
They become sufficient under the earlier index cap and size conditions. Also \(v(H_{138})\ge \lceil138/2\rceil-\lfloor\log_2 138\rfloor=62\) is necessary. Thus every candidate of a fixed parity agrees with a known candidate of that parity through at least 64 bits. Even a small portion of that agreement fixes the following data.

| Input | Sufficient earlier ending | m | \(\beta=m-4\) | \(C_A\) | D | Required \(v(H_A)\) | Word width W |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Even | 518,222 mod \(2^{19}\) | 6 | 2 | 142 | 70 | 72 | 74 |
| Odd | 2,107 mod \(2^{12}\) | 2 | −2 | 142 | 72 | 70 | 72 |

For the odd case the first 11 bits, 59, already show separation. The next bit fixes a representative above 138. In both rows the low 12 bits certify four borrows and any further bits preserve the result. [At138](At138.lean) proves the second moment on the whole indicated class. [TwoReturns](TwoReturns.lean) checks the borrow counts and the two witnesses.

**Where existence comes from.** For each row a single check at the right address \(138+2^D\), using cutoff 145 and content order 283, gives index three. The parent index is at most two. The balance law forces this to be a genuine seed with no loss at the parent and index zero on the left. This supplies an actual reference word before the congruence argument uses it.

**Where uniqueness comes from.** After the earlier ending fixes \(C_A,\beta\), the moment comparison requires agreement with the reference through \(W=C_A-D+p-1\) bits. Conversely that agreement implies the moment condition and the same costs. [LateCandidate](LateCandidate.lean) proves both directions. The right reading changes first at bit \(C_A+q\) for a change at allowance bit \(W+q\). The constant term costs at least one more. Thus agreement with the transferring reference through \(W+2\) bits characterizes the sole continuing word of four. [ReturnDigits](ReturnDigits.lean) · [LateAt138](LateAt138.lean).

## 4. Why no depths were skipped

At depth eight the index at 138 is at most three. It cannot increase on successive left steps. A live disk at step m fixes a unique input word in its parity through \(7+2(m-1)\) bits, by the previous [reading comparison](ContinuationWords.lean). A single separated extension proves that no extension from this word continues. That gives the cap of two at depth 14 in the even case and depth 10 in the odd case. All subsequent positive losses here require a seed. The two reference words therefore exhaust the later possibilities.

At earlier depths the same unique live word is enough. A continuing left and right example determine the two surviving choices, or one separation determines the stopping pattern. [FirstSix](FirstSix.lean) and [EveryDepth](EveryDepth.lean) verify the resulting residue table. Once a loss occurs the left index is at most one, which rules out a second loss at the same address. [ReturnWidth](ReturnWidth.lean).

## 5. What the arithmetic control checks

The [independent program](returns_check.py) clears denominators through index 137 with the least common multiple of 1 through 138. For the omitted terms \(j>138\), the first and second orders are at least 92 and 45 respectively, beyond the digits used. The page uses a factorial instead. Both recover the two low words by lifting. The program checks the translated integer products for the 16 final choices and a higher representative of each. It also compares all 17 relevant entries through depth 71 with the [original table](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json). [Saved calculation](../../receipt-archives/2026-12-22-room-a-stripes/returns-replay.json).

[Browser checks](again_reader.cjs) exercised every input from 0 through 262,143, all 16 late choices with their higher extensions, comma formatting, malformed values, a 3,081-digit input and 16 widths. [Record](../../receipt-archives/2026-12-22-room-a-stripes/again/replay.txt). This is a finite implementation check. The unrestricted mathematical result uses Lean.

## Unresolved

The general comparison needs a dominant term at 2, a certified low class fixing the second order and borrow count, and a cap and reference transfer at the new address. Separation alone has not been shown to supply all of these hypotheses. The two new right splits are classified at their stated depths. Their subsequent descendants remain a separate question.
