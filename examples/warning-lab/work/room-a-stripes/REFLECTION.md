# Why 78 and 59 go together

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Compare endings](paired.html) · [The family](RUNS.md) · [One candidate per allowance](LOCATOR.md) · [Density](RUN-MASS.md) · [Both proof readers](../../receipt-archives/2026-12-22-room-a-stripes/ReflectionAudit.json).

**The two stripes are reflections of each other at their own split.** At address 10 the low five bits of the even and odd entry words are 14 and 27. Their sum is 41, which leaves 9 modulo 32. At the full depth seven, pair each even ending x with the odd ending \(9-x\bmod128\).

| Even | Odd | Sum | Result at 10 |
| ---: | ---: | ---: | --- |
| 14 | 123 | 137 | Lose two |
| 46 | 91 | 137 | Lose two |
| 78 | 59 | 137 | Transfer |
| 110 | 27 | 137 | Lose two |

The reflection predicts the next child index three for both 78 and 59. Their later paths differ. [Follow them](trails.html) to see 78 lose a pair at 138 and 59 separate into two branches.

## The checked rule

For
\[
 a=2^n-2^p+2,\qquad 3\le p<n,
\]
the binary address a consists of leading ones, one or more zeros and a final 10. At **any** depth d with \(a<2^d\), suppose two natural allowances satisfy
\[
                       k+l\equiv a-1\pmod{2^d}.
\]
Then k and l agree on the occurrence of the seed, the local loss and whether index three passes to the right. A seed has parent index two and left index zero. [Stripes.Reflection.reflect](ReflectLoss.lean) proves all three conclusions.

The [two words](JoinedWords.lean) have a **shared** split depth d and a shared entry width e. The low e bits fix which inputs enter. The two words add to \(a-1\bmod 2^e\). At every other depth there is no loss at that address. At depth d the possibilities are exactly these.

| Width | Entries modulo \(2^d\) | Transfer exceptions | Lose two |
| --- | ---: | ---: | ---: |
| \(e=d-1\) | Four | None | Two even and two odd |
| \(e=d-2\) | Eight | One per parity | Three even and three odd |

In the second case the exceptional words also add to \(a-1\bmod 2^d\). See [Joined.exception](ReflectedFourth.lean), [the exact count](ReflectedCount.lean) and [four_or_six](ReflectionLaw.lean). All statements apply to whole allowance endings, including when higher bits of the input vary.

## Why the right child reflects

Take an entering k, set \(C=a+v_2\binom ka\) and \(T=C-d\). Write \(w_j(Y)=(-2)^j\binom Yj\) and
\[
 H_a(k)=\sum_{0\le j\le k,\ j\ne a}\frac{w_j(k)}{a-j},
 \qquad U(Y)=\sum_{j<a}\frac{w_j(Y)}{a-j}.
\]
Only finite polynomials are evaluated at the negative auxiliary argument \(x=a-1-k\).

1. Reversing the linear factors gives \(w_a(x)=w_a(k)\) since a is even. The [earlier complement formula](MirrorLaw.lean) gives \(U(x)-U(k)=w'_a(k)\). The entry word reaches at least a, so every factor \(k-j\) for \(0\le j<a\) has order below e. Removing one costs at most \(e-1\). The derivative therefore has order at least \(C-e+1\ge T+2\). [Reversal](ReflectionBase.lean) · [Correction](ComplementCost.lean).
2. The tail \(H_a(k)-U(k)\) costs at least \(a+1\) since \(j-v_2(j-a)\ge a+1\) above a. Also \(v_2\binom ka<e\), so \(T\le a-2\). For \(M=v_2((a-1)!)+v_2(a!)+C+2+d\) choose an ordinary \(l\ge a\) matching x modulo \(2^M\). Integer polynomial subtraction after clearing the denominators gives agreement of the two constants through order \(C+2\) and of the two linear sums through \(T+2\). Thus l enters at the same d with the same C. [Tail](ReflectTail.lean) · [Precision](ReflectRegular.lean) · [Transfer of the seed](ReflectedSeed.lean).
3. In the shortened sum, put \(z=2^d\). Shifting from a to \(a+z\) changes \(1/(a-j)\) by \(-z/((a-j)(a+z-j))\). Each denominator pair has the same two orders because \(a,j<2^d\). For \(j\ne 2,a\), the earlier estimate \(v_2(w_j/(a-j)^2)\ge-2\) works at both inputs. At \(j=2\) use \(w_2(l)-w_2(k)=2(l-k)(l+k-1)\). The order is at least \(p+1\), and each denominator costs p. All these changes therefore have the required precision. [Difference of the shifted sums](ReflectDrift.lean).
4. Including the outside factor z, the two right values agree to order \(2d-p-1+2\), precisely the cutoff of the [right-child test](RunValue.lean). [near_loss](ReflectedValue.lean) proves equality of loss for the long representative. The known allowance rule uses at most d bits. [copy](ReflectLoss.lean) returns to **any** partner with the prescribed d-bit ending.

If neither side enters, the bound of two on the parent prevents loss. Applying the argument in both directions removes the initial choice of an entering input.

## Unresolved

This reflection is local. It fails at 138, even when arbitrarily many digits of the reflection are required. [fails_outside](ReflectionLaw.lean) supplies two allowances for every precision of at least ten bits that agree on the split at 10 and differ at 138. Which other address shapes admit the reflection is open.
