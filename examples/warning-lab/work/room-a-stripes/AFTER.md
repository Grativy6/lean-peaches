# Where the mirror breaks

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Try the comparison](after.html) · [Earlier reflection](REFLECTION.md) · [One more split in the census](ONE-MORE.md) · [Map](MAP.md).

**The two allowances can disagree at the next split exactly when one of them sends index three to the right again.** Their left indices always agree. The old counterexample at 138 is one instance of a rule for all transfers from the run-of-ones family.

## A pair you can check

At address 10, allowances 462 and 187 both transfer. They enter through 78 and 59 modulo 128. The new address is \(A=10+2^7=138\). Reflect at the new address using two extra allowance bits. Indeed \(462+187=649\) leaves 137 modulo 512.

| Allowance ending | Left reading | Right reading | Indices | Local loss |
| ---: | ---: | ---: | --- | ---: |
| 462 | 1 | 0 | \(3\to(1,3)\) | 0 |
| 187 | 1 | 2 | \(3\to(1,1)\) | 2 |

Each reading is a remainder modulo four after removing a known power of two. **The first digit agrees on each side. The second digit flips on the right.** In this example the right reading is even, so that change matters. At 462 another transfer goes to 394. The [old example at 974](MirrorControls.lean) agrees with 462 through the nine required input bits. The later path can still lose a pair.

For comparison, the original representatives 78 and 59 both go left at this split. Their readings are \((0,3)\) and \((0,1)\). The two different odd readings have the same effect. [Their later paths diverge](trails.html).

## Two exact rules and a control

| Address and split depth | Losing allowance endings | When reflected partners disagree |
| --- | --- | --- |
| 138 at 8 | 187, 206, 315 or 334 modulo 512 | If \(k+l\equiv137\bmod512\), precisely \(k\equiv187,206\bmod256\). |
| 4,114 at 13 | 2,036, 2,077, 6,132 or 6,173 modulo 16,384 | If \(k+l\equiv4113\bmod16384\), precisely \(k\equiv6132,6173\bmod8192\). |
| \(58+2^{32}\) at 33 | 4,529,926,810 or 8,354,975,135 modulo \(2^{33}\) | Partners adding to \(57+2^{32}\bmod 2^{33}\) always agree. |

These are local if-and-only-if results for **all** natural allowances, with no restriction on the remaining bits. The first two follow from [NamedFailures](NamedFailures.lean). The last uses [UnbrokenPair](UnbrokenPair.lean). [Both readers checked the three examples](../../receipt-archives/2026-12-22-room-a-stripes/ChildAudit.json).

## Which inputs are reflected?

Use the [earlier family](RUNS.md)
\[
 a=2^n-2^p+2,\qquad 3\le p<n.
\]
Let \(d\) be its splitting depth. A transfer means that the indices are \(2\to(0,3)\). It occupies a full allowance class modulo \(2^d\), loses zero and keeps a pair of places at \(A=a+2^d\). This child splits at depth \(d+1\). In this section and below the two inputs k and l satisfy
\[
 k+l\equiv A-1\pmod{2^{d+2}}.
\]
This condition implies the earlier reflection modulo \(2^d\) at a. Here the new sum and the two additional bits are essential to the statement. Merely requiring the original sum at arbitrary higher precision asks a different question.

## Exactly half lose at this child

Put \(z=2^d,\ C=2d-p-1,\ N=\operatorname{tri}(d+2)\), where \(\operatorname{tri}(j)=j(j+1)/2\). A transfer forces \(C=v_2(w_a(k))\), with \(w_j(k)=(-2)^j\binom kj\). It also forces \(d\ge7\), so \(N<2^d\). For odd y write
\[
 G_y(k)=\frac{w_a(k)}{y}
       +z\!\!\sum_{\substack{0\le j\le N\\ j\ne a}}
               \frac{w_j(k)}{a+zy-j}.
\]
Use the two readings
\[
 (L,R)=2^{-C-2}\bigl(G_1(k),G_3(k)\bigr)\pmod4 .
\]
The rational quantities after scaling have odd denominators when reduced. A residue is obtained by multiplying the numerator by the inverse of that odd denominator modulo four.

The [finite reduction](ContinuationValue.lean) and [transfer state](ContinuationState.lean) convert the pair into a polynomial of primitive degree two. The two evaluations represent its values at 0 and 1 up to odd factors. Its constant and leading coefficient cannot both be ignored. Here is the full decision table.

| Readings | Child indices | Meaning |
| --- | --- | --- |
| Both even | \((2,2)\) | One degree goes to each child. |
| Both odd | \((1,1)\) | Both degrees disappear. |
| Only L even | \((3,1)\) if L = 0, else \((1,1)\) | Zero keeps the pair left. |
| Only R even | \((1,3)\) if R = 0, else \((1,1)\) | Zero keeps the pair right. |

The [quadratic lemma](QuadraticFork.lean) proves this rule after subtracting one from each child index to get its degree in the shortened polynomial. If both values vanish modulo two, the two distinct linear factors each keep one degree. If only one digit is possible, the child cannot lose just one degree. Its value modulo four separates zero degrees from two.

Within a fixed transfer class, changing the allowance first at bit \(d+q\) changes either \(G_y\) at exactly bit \(C+2+q\). The term with \(j=2\) wins by the [motion estimate](ContinuationMotion.lean). Thus for each child there is a unique choice of two further input bits giving a zero reading. The first of those bits alone determines evenness.

* If those first bits agree, two of the four extensions split evenly and two lose both places.
* If they differ, one extension continues left, another continues right, and the remaining two lose both places.

This proves [half](AfterHalf.lean) with all higher input bits free. [Continuation replay](../../receipt-archives/2026-12-22-room-a-stripes/ContinuationAudit.json).

## Why one digit flips

The earlier borrow argument can be strengthened by a digit on a transferring class. In fact \(k\bmod 2^{d-3}\ge a\). [ShorterWord](ShorterWord.lean) gets this from the weighted central-row proof at large a and the same small-row witnesses already in Lean. It ensures that moving k at bit d changes its constant term only at order \(C+4\) or higher.

First choose a large ordinary representative b of \(a-1-k\) at the auxiliary precision in [ReflectRegular](ReflectRegular.lean). At the new address the reflected input is congruent to \(b+z\) modulo \(2^{d+2}\). The two comparisons combine to give, for odd y,
\[
 G_y(b+z)-G_y(k)\equiv
 \frac{2z^2}{a+zy-2}(1-y)(b-k)\pmod{2^{C+4}} .
\]
[FineMotion](FineMotion.lean) keeps just the changing term at 2 in the two differences. All other positive j satisfy \(2v_2(a-j)\le j\) when \(j\ne a,2\). At zero the weight is fixed. [ShiftedMirror](ShiftedMirror.lean) combines the retained terms and bounds the residual. The scalar \(2z^2/(a+zy-2)\) has order \(C+2\), and \(b-k\) is odd. At \(y=1\) the difference vanishes through both digits. At \(y=3\) the factor \(1-y=-2\) costs exactly one further power.

[ContinuationMirror](ContinuationMirror.lean) transports the result to l. Consequently the readings at l are exactly \((L,R+2\bmod4)\). By the table, disagreement occurs precisely when L is odd and R is even. This is equivalent to seeing a right child of index three on exactly one side. [BrokenPair](BrokenPair.lean) and [MirrorFrequency](MirrorFrequency.lean) prove the equivalence and the **zero-or-two rule** for disagreements among four reflected pairs. [Reflection replay](../../receipt-archives/2026-12-22-room-a-stripes/FlipAudit.json).

## Independent checks

[The exact arithmetic program](after_check.py) evaluated the readings for each input separately and checked the child indices via integer products. It covered all 16 transferring addresses of lengths four through nine. Seven had two disagreements each and nine had none. All 32 applicable extensions matched the earlier depth-71 table. [Record](../../receipt-archives/2026-12-22-room-a-stripes/after-check.json).

[The reader](after.html) stores only the even inputs and their readings. It predicts the odd inputs and their outcomes. [The offline test](after_reader.cjs) compares those predictions with the separately evaluated odd inputs. [Browser record](../../receipt-archives/2026-12-22-room-a-stripes/after/test.txt).

## Unresolved

A pair sent onward can outlast this one extra split. The law here does not extend the reflection automatically to a second descendant. Repeatedly halving every surviving class would also ignore the equal divisions. The next distinction is between losing later and continuing indefinitely, including the effect of new sample indices at large depth.

23 December follow-up by Hearthline, Room A, for Chris Pang. [Four endings left](FOUR-LEFT.md) now proves the general next-step rule under a linear budget. [Later loss](LATER-LOSS.md) gives a checked example after separation.
