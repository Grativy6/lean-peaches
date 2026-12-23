# Sample 7 and the twentieth bit

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Compare the digits](seven.html) · [Original sum](half.html) · [Source map](MAP.md) · [Proof replay](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-seventh-sample) · [Finite checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#reading-the-digits).

**Which claim changes?** In the [half-range study](HALF.md), a loss of distinct 2-adic roots on the second allowance has to supply an address passing many tests. At 316 appended zeros, the last address passed four extra tests. At 1,045 zeros another passed six. Both used sample 7. We now know exactly how to read this particular test using two binary strings.

**In Lean.** A translated square tests the same sum in both directions. If this route survives to the required depth at two widths \(m<n\), then \(n\ge2m-22\). At most logarithmically many widths can keep this route alive.

**Finite computation.** Through 4,194,304 appended zeros, no width keeps this route alive through check 20. One gets through check 19, at **3,765,136**. At **1,653** the digit test predicts a first failure at 17. Evaluating the original sums in both directions confirms that prediction. Every label on both starts for this last multiplier was also checked. At the larger widths we only check sample 7 on the second start.

## Read one width

Let \(m\ge28\) and \(L=2^{m-2}\). The [candidate conditions](HalfMoment.lean) on the second start at \(i=7\) force the block number to be 1. Its offset u is odd and \(0<15u<L\). The multiplier t, allowance k and ordinary address a are
\[
              t=L+u,\qquad k=1+2^mt,\qquad a=7+2^{m+4}u .
\]
For \(0\le e\le m\), check e requires
\[
 v_2(W_e)\ge 2m+e,\qquad
 W_e=\sum_{j=0}^{4m+e}\frac{(-2)^j\binom{k}{j}}{a-j}.
\]
A loss witnessed here needs **every** check at the same address. In particular it needs the portion \(0\le e\le m-4\), where the following rule applies.

1. Choose an odd x solving \(449x^2+15\equiv0\pmod{2^{m+e}}\). Such an x always exists. The [binary theorem](SevenWord.lean) works with any such choice.
2. Take the low \(m-2\) bits of x and of its negative. At most one residue u can satisfy \(15u<L\). If neither does, this route is excluded by size.
3. In the chosen sign, read the next \(e+1\) bits, starting at position \(m-2\), low bit first. They must agree with the low \(e+1\) digits of
\[
                             \theta=\frac{339113}{201601}.
\]
Here binary digits of the fraction mean the unique h modulo \(2^{e+1}\) satisfying \(201601h\equiv339113\). The first 25 digits in reading order are

~~~text
1001010010110001100100100
~~~

The first disagreement at position j in this comparison means check j fails. Position 0 is the original check. A run of 17 matches passes checks 0 through 16.

## Why it works

The Lean declarations are in `Stripes.Seven`. Everything below uses finite rational sums.

### Start at the pole at zero

Write \(N=k-1=4L(u+L),\ z=a-7=64Lu,\ w_j=(-2)^j\binom{k}{j}\). Let \(F_J(x)=\sum_{j=0}^J w_j/(x-j)\). The [odd reciprocal identity](OddReciprocal.lean) gives, for \(N=2n\),
\[
    -\sum_{j=1}^k w_j/j =
      2\sum_{r=0}^{n-1}\frac1{2r+1}+\frac2{2n+1}.
\]
One proof takes differences in k using Pascal's identity. At each step the increment is \((1-(-1)^{k+1})/(k+1)\) when moving from k to \(k+1\).

Pairing the reciprocals at r and \(n-1-r\) shows that the sum over the n odd terms equals
\[
 n\sum_{r<n}\frac1{(2r+1)(2n-2r-1)} .
\]
The inner sum has order at least \(m-1\) since \(2^{m-1}\mid n\). To see the divisibility, split a sum of length \(2l\) into halves. Corresponding summands differ by a multiple of \(2l\) in the 2-adic integers. The doubled first half supplies the next factor of two by induction. All denominators are odd. Including the outside n gives order at least \(2m-2\).

Take \(J=4m+e-7\). [ZeroExpansion](ZeroExpansion.lean) then gives
\[
           z F_J(z)=1+2z(1-N+z)+O_2(3m+3),
\]
where \(O_2(h)\) denotes order at least h. The omitted tail at zero costs at least \(2m-1\). After removing the pole, the linear change \(2z\) comes from \(j=1\). At \(j\ge2\) the weight has order at least \(m+j-\lfloor\log_2 j\rfloor\), which pays for both denominators in the difference of the fractions.

### Walk seven steps

[Summation by parts](SevenShift.lean) uses \((j+1)w_{j+1}=-2(k-j)w_j\) to give
\[
 (x+1)F_{J+1}(x+1)+2(k-x)F_J(x)
      =w_{J+1}-\sum_{j=0}^J w_j=1+O_2(J+1).
\]
The final equality uses odd k and the omitted tail. Start with \(Q_0=z,\ P_0=1+2z(1-N+z)\). At steps \(j=0,\ldots,6\) set
\[
 Q_{j+1}=(z+j+1)Q_j,\qquad P_{j+1}=Q_j+2(z+j-k)P_j .
\]
The second step multiplies the error by \(2(z-N)\), of order at least \(m+1\). [SevenWalk](SevenWalk.lean) gives
\[
           Q_7 W_e=P_7+O_2(4m+4),\qquad v_2(Q_7)=m+8 .
\]
The latter order is \(v_2(z)+v_2(7!)\), since u is odd. The cut has moved from \(4m+e-7\) to \(4m+e\).

### Keep the first correction

[The exact polynomial identity](SevenPrice.lean) is checked including its integer remainder R,
\[
  P_7=4096L^2(A+L^2 R),\qquad
  A=15+449u^2+Lu(2684+35126u^2).
\]
Put \(Y=201601u+339113L\). Completing the square yields
\[
 449\cdot201601^2 A\equiv
 (449+35126Lu)\bigl(449Y^2+15\cdot201601^2\bigr)\pmod {L^2}.
\]
The factors outside A and the parentheses are odd. Since \(v_2(4096L^2)=2m+8\) and \(m+e\le2m-4\), both error bounds suffice. Thus [criterion](SevenCriterion.lean) gives the equivalence
\[
        v_2(W_e)\ge 2m+e
        \quad\Longleftrightarrow\quad
        2^{m+e}\mid 449Y^2+15\cdot201601^2 .                        \tag{1}
\]
For a lifted x from step 1, (1) asks for \(Y^2\equiv(201601x)^2\) at the same precision. Both values being squared are odd. Of their sum and difference, one has order one. Thus \(Y\equiv\pm201601x\pmod{2^{m+e-1}}\). Write the chosen sign as \(u+Lh\), cancel L, and the test is precisely the comparison in step 3.

## Why deep returns have to be far apart

[SevenGap](SevenGap.lean) compares two successful tests at widths \(m<n\) with extra budgets e and f. Their translated integers \(Y_m,Y_n\) are positive and strictly ordered by \(15u<L\). They satisfy \(Y_m+Y_n<2^{n+18}\). If both tests pass, the two squares have the same target at the smaller precision. The [same-target lemma](SquareTarget.lean) gives
\[
                           \min(m+e,n+f)\le n+18.
\]
Use \(e=m-4,\ f=n-4\) to obtain \(2m\le n+22\). If an increasing chain starts at width at least 28 and every member survives that long, the member at zero-based index j is at least \(22+6\cdot2^j\).

This only bounds the widths that survive this particular test. [SevenBranch](SevenBranch.lean) proves that at any width with no such survivor, every actual loss on the second start must supply a different sample with all its original conditions. Other samples and the first start remain separate questions.

## Finite checks

[The first implementation](seven_bits.py) lifts one root through \(4,194,304+24\) bits. It starts with an inverse square root of \(-6735\) and multiplies by \(-15\). For each sign y it tests all positions \(n=m-2\) at once. Let \(u=y\bmod 2^n,\ B=\lfloor y/2^n\rfloor\). The carry \(\lfloor15u/2^n\rfloor\) lies between 0 and 14. It vanishes exactly when the low four bits of \(\lfloor15y/2^n\rfloor\) equal those of \(-B\). For check 0 we need B odd. In that case the low four bits of B and \(-B\) differ by XOR 1110. This explains the bit masks in the program. Every later comparison intersects another mask.

[The second implementation](seven_replay.py) substitutes \(x=1+4s\) and lifts \(58+449s+898s^2=0\) with an odd derivative. It walks through each digit and updates the multiplication carry, comparing the next bits to the fraction whenever the carry is zero. The [records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#reading-the-digits) agree on the location masks for both signs at all 25 checks. The leading free bit of the lifted square root is immaterial.

| Check e | 0 | 5 | 10 | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Widths passing | 278,632 | 8,685 | 258 | 8 | 6 | 3 | 2 | 1 | 0 |

| Width m | Sign for the root congruent to 1 modulo 4 | First failing e |
| ---: | :---: | ---: |
| 1,653 | − | 17 |
| 1,315,557 | + | 17 |
| 1,709,089 | + | 17 |
| 2,547,547 | − | 18 |
| 3,627,607 | + | 19 |
| 3,765,136 | − | 20 |

The direct [forward and backward checks](half_seven.py) at 1,653 gave order 3,322 against 3,323 required. The [second record](../../receipt-archives/2026-12-22-room-a-stripes/seven-replay.json) gives the exact multiplier and address. At the five larger widths the proof and the arithmetic on the translated square supply the check, without summing millions of fractions. Every width here has \(m-4\ge24\), so failure by check 20 rules out a deep survivor in this entire finite range.

## Unresolved

No fixed budget through 19 suffices for this sample. We have no proof that 20 or any larger fixed budget works at every width. The spacing theorem still allows infinitely many deep returns. Excluding this sample does not settle other routes, the whole half range or the separate question of actual hits.
