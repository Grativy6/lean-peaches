# Why the quarter-rate prediction lasts 61 levels

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [The reflection](MIRROR.md) · [Try the addresses](stripes.html) · [Counting lemmas](FourWords.lean) · [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/FourWordsAudit.json).

At 10 modulo 128, six input endings lose two degrees immediately. Two get through with a pair still in play, **59 and 78 modulo 128**. Follow just this subtree and count the fraction of allowances with a new loss at each depth.

| Split depth | Given 59 | Given 78 | Among all allowances |
| ---: | ---: | ---: | ---: |
| 8 | \(1/2\) | \(1/2\) | \(1/128\) |
| 9 | \(1/4\) | \(1/4\) | \(1/256\) |
| 10 | 0 | \(1/8\) | \(1/1024\) |
| 11 | 0 | \(1/32\) | \(1/4096\) |
| \(D=10,\ldots,69\) | 0 | \(2^{3-2(D-7)}\) | \(4^{-(D-5)}\) |
| 70 | 0 | \(2^{-123}+3\cdot2^{-69}\) | \(2^{-130}+3\cdot2^{-76}\) |

Thus the geometric rule holds from 9 through 69 inclusive. **Four root addresses qualify at each later step on the 78 side. Each step requires two more allowance bits per address.** That gives a factor of four. The same four-address calculation continues at 70. An additional pair of classes appears there when the sample at 138 becomes relevant again.

The [independent calculation](fold_check.py) predicted all 378 recorded classes in this subtree at depths 8 through 70 before reading the [original class list](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json) for comparison. It uses an odd input and a derivative. The earlier traversal searched over moment labels. [Receipt and sample words](../../receipt-archives/2026-12-22-room-a-stripes/fold.json). The finite counting lemmas are in Lean with explicit shift assumptions. Meeting these assumptions and excluding the other terms are written arguments below.

## 1. One odd input and two possible starting words

Use the [moment index L](PARITY.md). From depth four on, the right index is positive, the left never increases, and a loss cannot be one. At the first split the [cutoff calculation](FirstStripe.lean) and [two-bit rule](MIRROR.md) give a right index of three for 59 and 78. The left index is always at most one, and for the other endings the right index is also at most one. At the cutoff 13 the left disk has one sample and the right has none, so these statements follow directly from the three degrees in the trace. Appending a sample changes its count and degree together. Extra zero-weight factors above k also change these together.

The only ordinary addresses below this split that might have a zero left child through level 71 are 10 and 138. Indeed a new address has the form \(a=c+256t,\ c\in\{10,138\},\ t\ge1\). Then
\(a>71(\rho(c)+t)\ge71\rho(a)\), where \(\rho\) counts one-bits. This contradicts the [address bound](PARITY.md) for a zero. At 10 or 138 itself an index already at most one cannot cause a loss. Its new right descendants cannot go from two to three without a zero left child. Therefore it suffices to consider the two selected endings, and the right side of the original split.

Write
\[
 X=10+128Y,\qquad Y\text{ odd},\qquad D=7+h,\quad h\ge1 .
\]
At depth D the center is \(10+128y\) for an odd \(y<2^h\). Consider initially the short sum
\[
 G(Y,k)=\frac18\sum_{i=0}^{137}\frac{w_i(k)}{10+128Y-i}
       =\frac{U(k)}Y+g(k)-W(k)Y+R(Y,k),
\]
where \(w_i(k)=(-2)^i\binom ki\), \(U=\binom{k}{10}\), and
\[
 g=\frac18\sum_{i\ne10}^{137}\frac{w_i}{10-i},\qquad
 W=16\sum_{i\ne10}^{137}\frac{w_i}{(10-i)^2}.
\]
Here R starts at degree two. Only the pole at 10 has been separated. Every other denominator at 10 has order at most six. Its geometric series converges on the whole unit disk.

For both starting words, U and W are odd, and the coefficients of R have order at least four. To check the latter, the coefficient at power l from i has order
\[
 v(w_i)-3+7l-(l+1)v(10-i).
\]
For \(l=2\), \(i=2\) costs \(2-3+14-9=4\), and at 0 the cost is eight. For the others below 16 check the gaps \(10-i\) directly. At 16 and above use \(v(10-i)\le6\). Later powers cost at least one more each.

For inputs differing first at bit n with \(n\ge7\), the change of g has exact order \(n-5\) by the term at 2, as in [the reflection calculation](MIRROR.md). The changes of U and W have order at least \(n-3\) and \(n-1\), respectively. For R the order is at least \(n+3\), by the same coefficient estimate with \(v(w_i)\) replaced by \(n+i-\lfloor\log_2 i\rfloor\) at positive i. At \(i=0\) there is no change. Consequently for fixed odd y,
\[
 v(\Delta_k G(y,k))=n-5,\qquad v(\Delta_k G'(y,k))\ge n-3. \tag{1}
\]
A prime here differentiates Y. The three sample evaluations use exact rational arithmetic.

| k | U modulo 8 | W modulo 8 | \(v(G(1,k))\) | \(v(G'(1,k))\) |
| ---: | ---: | ---: | ---: | ---: |
| 59 | 1 | 3 | 6 | 2 |
| 78 | 1 | 7 | 6 | 6 |
| 125,006 | 1 | 7 | 12 | 6 |

For all odd y, \(G(y,k)\equiv0\bmod4\). Indeed this holds at one by (1) and the table. The difference of \(U/Y-WY\) from its value at one is \(-(y-1)(U/y+W)\), a multiple of four. Also
\[
 G'(y,k)\equiv-U-W\bmod8 ,
\]
since \(y^2\equiv1\bmod8\), the degree-two term of R gains a bit under differentiation, and the remaining terms already cost at least five. Thus the derivative has order exactly two on the 59 side, and at least three on the 78 side.

## 2. What makes one address qualify?

Expand \(G(y+2^h Z,k)\) in Z. The first two coefficients are \(G(y,k), 2^hG'(y,k)\). The quadratic coefficient has order \(2h\), because its unscaled value is the odd \(U/y^3\) plus an even term. Later coefficients cost at least \(3h\). In the moment formula these are the positive moments with one common multiplier \(2^{D+3}\), up to the treatment of the later samples in section 4. Thus the short degree is two, or equivalently L is three, precisely if
\[
 G(y,k)\equiv0\bmod 2^{2h},\qquad G'(y,k)\equiv0\bmod2^h .\tag{2}
\]

Fix a starting word \(b=59\) or 78. On \(k=b+2^7u\), equation (1) makes \(G(y,k)/4\) an exact binary isometry in u. Matching the first test selects **one** class modulo \(2^{2h+5}\) in k, of relative weight \(2^{2-2h}\) in this starting word. The derivative test is constant there by (1). Call y qualifying if the second test passes on that class.

For a qualifying address, exactly half its selected class loses two degrees. Here are the details, since that proportion depends on lifting through both children.

* If \(v(G')=h\), the normalized reduction is \(Z^2+Z+c\). For c odd there are no binary digits available. For c even both digits are simple. Exactly half of the selected inputs have c odd.
* If \(v(G')>h\), the reduction is \(Z^2+c\), with one possible digit. At each digit \(t=0,1\), the linear coefficient on the child is divisible by \(2^{2h+2}\), since \(G'(y+2^h t)\equiv G'(y)\bmod 2^{h+1}\). For the higher terms in this last assertion, a change at order h in Y contributes at least \(2h\) and the first derivative change gains a factor two. The child's quadratic coefficient has exact order \(2h+2\). That child retains degree two exactly if \(G(y+2^h t,k)\) vanishes modulo \(2^{2h+2}\). These two child tests select one each of the four extensions, disjoint because \(Z^2+c\) has one root digit. The other two extensions lose both places.

[half_regular and half_double](FourWords.lean) check these counts on finite integer representatives under the displayed bit-change and compatibility hypotheses. For the second lemma the two test sets before the extra digits are equal. Every input matching at y matches through the same precision at \(y+2^h\) by (2), and the two sets have the same finite size by (1). In either case the contribution per qualifying address is \(2^{1-2h}\) conditional on b.

## 3. Count the addresses, without following all their descendants

At h = 1 both branches have one qualifying address. At h = 2 both have two. Starting at h = 3 there are none for 59. To count for 78, fix h and for each odd y choose \(k_y\) in the selected allowance class of (2). Write \(S(y)=G'(y,k_y)\). If \(y'\equiv y\bmod4\) and \(s=v(y'-y)<h\), then
\[
 v(S(y')-S(y))=s+1 .\tag{3}
\]
At fixed k the term \(-U/y^2\) gives exactly \(s+1\), since \(v(y+y')=1\). The remainder's derivative changes at order at least \(s+4\). To account for the changed k, expand G at y. Its change in y has order at least \(\min(s+3,2s)\ge s+2\). Both selected values vanish through \(2h\), and \(s+2\le2h\). By (1) \(k_y,k_{y'}\) agree through at least \(s+7\) bits. Changing this argument of the derivative costs at least \(s+4\). This proves (3).

Now write \(y=c+4u,\ c=1,3\). On each class the derivative is divisible by eight. Changing u at bit n changes the derivative at bit \(n+3\). There is exactly one low word of \(h-3\) bits of u matching the derivative test, and one further free bit since y is read at width h. That gives **two words on each side, four in all**. [four_words](FourWords.lean) proves this count. All tests can use integer representatives at finite precision. No infinite input parameter or choice of an analytic root is required.

It follows that through these ordinary quadratic splits, on the 78 side the contribution at \(h\ge3\) is \(4\cdot2^{1-2h}\). Multiplying by \(2^{-7}\) gives \(4^{-(D-5)}\). At h = 2 the two starting words together also give this value.

## 4. Check the discarded terms, especially 138

The preceding calculation used a short sum. We now check exactly where it applies to the full tree. At width h divide the moments by the common \(2^{D+3}=2^{10+h}\). An outside index \(i\not\equiv10\bmod128\) with \(i\ge139\) costs at least \(i-6-3\ge130\) after scaling, since its denominator costs at most six. An index \(i\ge266\) congruent to 10 costs at least \(i-10-h\), including when internal. These bounds are sufficient on parents and children through h = 63, where the greatest order needed is \(2h+2=128\). If the center itself exceeds k its internal weight is simply zero.

Only the index 138 is left. It costs at least \(128-h\) at width h, or \(127-h\) at the next width. For \(h\le41\), \(127-h>2h+2\), so neither generation is affected.

### Farther from 138

For \(42\le h\le63\) and \(s=v(y-1)\le5\), include the extra term
\[
 G^+(y,k)=G(y,k)+\frac{w_{138}(k)}{2^{10}(y-1)} .
\]
The term has order at least 123, its derivative at least 118, and its quadratic Taylor coefficient at least 113. At degree l after substituting the increment \(2^h Z\) its order is at least \(128-s+l(h-s)\). Its variation with an allowance change at bit n is even smaller by the [weight bound](StripeCongruence.lean). Hence (1), the unit quadratic and the half-loss test hold for the corrected function at these addresses.

Although the constant can affect the particular allowance digits, it cannot change which addresses qualify. The selected words for G and \(G^+\) agree through at least \(5+\min(123,2h)\) allowance bits by (1). The derivative test at precision h is unchanged, including the effect of changing k. The [program](fold_check.py) includes this term on the far part even at early levels where it is invisible.

### Close to 138

Suppose \(y\equiv1\bmod64\), still with \(42\le h\le63\). On the 78 side, any old constant of order below 12 wins outright. Otherwise, the sample at \(k_*=125006\) and (1) imply
\[
 k\equiv k_*\bmod2^{17},\qquad
 v(G'(y,k))=6,\qquad v(w_{138}(k))=142 .
\]
Indeed \(G(1,k_*)\) has order 12 and \(G'(1,k_*)\) order six. The change of G along a multiple of 64 costs at least 12, and the derivative change at least seven by the reciprocal-square calculation. The last weight has order 142 by four borrows at the representative, and the digit bound keeps it fixed. On the 59 side the derivative has order two. If the old constant has order at least six, then \(k\equiv59\bmod2^{11}\). Subtracting 138 needs at least four borrows and so \(v(w_{138})\ge142\). With old constant of order less than six, that constant again wins.

For \(y\ne1\) in this near part, \(s=v(y-1)\le h-1\le62\). The additional derivative costs at least \(132-2s\ge8\), with strictly higher orders for its subsequent terms after scaling. Thus on either side the scaled linear term of order \(h+6\) or \(h+2\) beats every higher term. The parent has index at most two. Its left child cannot be zero since its address is greater than 138, by section 1. Such a parent cannot lose a pair.

For \(y=1\), the term at 138 is **internal**. Its scaled order is at least \(132-h\) on the cases still under consideration. On the 59 side it remains above \(h+2\) through h = 64. On the 78 side it meets \(h+6\) for the first time at **h = 63**. Even at equality a minimizing linear term gives positive index because the last minimizer is used. Thus through h = 62 the left child stays positive, and neither side loses from this address. For h = 63 the parent's internal term on the 78 side ties the scaled linear term at order 69 if the regular constant also has order at least 69. Otherwise that constant wins.

## 5. The extra split at depth 70

Take \(y=1,\ h=63,\ D=70\). The condition \(v(G(1,k))\ge69\) gives one class modulo \(2^{74}\) within the 78 side, by (1). At this class the full unscaled internal order is 142. The quadratic moment also costs \(2D+2=142\) since \(G'(1,k)\) has order six and measures \(-16V_{138}\) through more than sufficient precision. The parent has index two and the left child zero.

After removing the common power the value needed to test the right child is, modulo four,
\[
 Q(1)=\frac{\binom{k}{138}}{16}
           +\frac{G(1,k)}{2^{69}}+\frac{G'(1,k)}{2^6} .
\]
This follows by expanding \(w_{138}+2^{70}H_{138}Y-2^{140}V_{138}Y^2\) at one and dividing by \(2^{142}\). The cubic and later contributions from the short sum have strictly more than the required two spare bits, by the preceding estimates. The constant and quadratic coefficients are odd. As in [the right-child test](MIRROR.md), the loss is two exactly when \(Q(1)\) is nonzero modulo four.

Across the four lifts modulo \(2^{76}\), only the middle term changes at this precision. For the first term use the binomial change bound at 138, and for the last term use (1). Each value modulo four appears once. The three losing words combine into
\[
 \begin{array}{c|c}
 \text{remainder}&\text{width}\\\hline
 26589047229808068520014&75\\
 45478513161286649374798&76
 \end{array}
\]
of combined weight \(3\cdot2^{-76}\). [The Lean checks at 70](BitBoundary.lean) independently establish positive losses for these classes. In the [two individual traces](../../receipt-archives/2026-12-22-room-a-stripes/mirror-control.json), the index at 138 is three at depths 8 to 13, two from 14 through 70, and zero at 71. Thus the loss at 70 is separate from the ordinary four qualifying addresses.

## 6. Why adding the weights is valid

For any fixed k, before the return there can be only one active index three in this subtree at a time. Its children are positive and sum to at most four. If both are two, neither can subsequently give a three without a zero left child. If one is three the other is at most one. A loss at a three leaves both children at one. An index at most one can start a two on a right turn, but the new address exceeds the size limit for a further zero.

The only return through depth 70, at 138 itself, requires the index there to have stayed at least two along every left turn. It therefore cannot coincide with an earlier loss. Nor can a different index three survive beside a two on this path. This proves disjointness for the addition in the table. The direct class comparison in [quarter_check.py](quarter_check.py) checks the same fact arithmetically.

## Unresolved

The proof of stable four-address counting uses the specified range of depths. At higher precision other samples can intervene. The first break demonstrates why the geometric series cannot simply be extended forever. The checks in [FourWords](FourWords.lean) concern the finite counts under their hypotheses. The derivative bounds and their application to the original moments are written mathematics. These calculations concern the 10 modulo 128 subtree, independently of other possible losses for the same allowance.
