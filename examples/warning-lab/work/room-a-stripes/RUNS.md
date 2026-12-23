# Two stripes from a run of ones

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Follow the nine exceptions](trails.html) · [Proof map](MAP.md) · [General seed test](SEEDS.md) · [Return](RETURN.md).

**At address 10, the two stripes are the two ways to reach the same kind of split.** The even allowances enter at 14 modulo 32. The odd ones enter at 27 modulo 32. Three quarters of each stripe lose a pair there. The remaining quarter sends an index three to the right, where the story can change again.

This is the smallest instance of an infinite family. [Stripes.Run.family](RunFamily.lean) covers **every** address whose binary expansion is a nonempty run of ones, one or more zeros, then 10. [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/RunAudit.json) accepted the theorem, including the small cases.

## The 127 losses

| Entry at this address | Direct loss | Transferred, then lost | Transferred, then separated |
| --- | ---: | ---: | ---: |
| 10 | 96 | 27 | 5 |
| 18 | 3 | 1 | 0 |

That accounts for \(96+27+3+1=127\) losing allowances in the census from 2 through 2,048. [The program](run_routes.py) predicts the outcome first, then compares it with the earlier counts and exact loss locations. [All 2,047 entries matched](../../receipt-archives/2026-12-22-room-a-stripes/run-paths.json).

* **Five false positives** are 59, 590, 955, 1,083 and 1,979. Each entered at 10, moved to 138, and eventually split into two children of index two. That split lost zero. The separate full census finds no losses elsewhere at those inputs.
* **Four missed inputs** are 29, 1,012, 1,053 and 2,036. All four enter at 18. The first three lose directly. At 2,036 the right child is \(18+2^{12}=4\,114\). Its next split loses two. [after_2036](RunExamples.lean) certifies this route even when arbitrary higher bits are added above bit 13.
* **78 is a useful control.** It escapes the first loss at 10, moves to 138 and stays at that address for two more levels. The split at depth 10 finally loses two. Declaring every transfer safe would miscount it.

[RunTrail](RunTrail.lean) checks both children at each step. [RunCensus](RunCensus.lean), [replayed by both readers](../../receipt-archives/2026-12-22-room-a-stripes/RunCensusAudit.json), checks the 32 paths from 10 for the displayed 13-bit endings and proves a deficit of at least two throughout **127 whole 14-bit classes**. The earlier [full numerical census](../../receipt-archives/2026-12-22-room-a-stripes/counts.txt) supplies the exact totals for the individual representatives. The proof makes no assertion that the remaining inputs are free from later losses on all extensions.

## The general rule

An **allowance** is k. An **address** a is the low part of the argument of \(F_k(X)=k!\sum_{i=0}^k\binom Xi\). At depth d its two children are a and \(a+2^d\). The [relative index](BRIDGE.md) is the degree left after removing common powers of two and reducing modulo two, plus one minus the count of sample integers in that disk. A split with indices \(L\to(L_0,L_1)\) loses \(1+L-L_0-L_1\) degrees.

Write
\[
 a=2^n-2^p+2,\qquad 3\le p<n .
\]
For each parity of k separately, there is **one depth \(d>n\)** and **one word \(z\bmod2^e\)** at which the split can have index two with zero on the left. This event is called a seed. Its presence is equivalent to having that depth and that ending. All other splits at this ordinary address lose zero.

| Width of the word | Consequence throughout that word |
| --- | --- |
| \(e=d-1\) | Every extension loses two at the designated split. |
| \(e=d-2\) | Exactly three of the four two-bit extensions lose two there. The fourth gives \(2\to(0,3)\), losing zero. |

This is the precise [Pattern](RunLoss.lean) in the theorem. The alternatives refer to the parity of \(C+p+1\) below. They can be applied without a hypothesis on any other address or on the parity of the final deficit. The result concerns one local split. Its contribution to the total is permanent.

### Reading the word

Let \(v=v_2\) with \(v(0)=+\infty\). Put
\[
 w_j(k)=(-2)^j\binom kj,\quad
 H_a(k)=\sum_{0\le j\le k,\ j\ne a}\frac{w_j(k)}{a-j},\quad
 V_a(k)=\sum_{0\le j\le k,\ j\ne a}\frac{w_j(k)}{(a-j)^2}.
\]
For one specific k the calculation is short to state. If \(k<a\), no loss is possible here. Otherwise set
\[
 C=a+v\binom ka,\quad d=\lfloor(C+p+1)/2\rfloor,\quad
 T=C-d,\quad e=T+p-1 .
\]
The seed is present exactly when \(v(H_a(k))\ge T\) at this d. There can be no second depth at the same address. If \(C+p+1\) is odd every such seed pays two. Otherwise the right evaluation in [the general test](SEEDS.md) decides the remaining bit of information.

To **find all k at once**, fix the parity. Starting with its representative 0 or 1, extend by one bit at a time. At width j keep the unique word x of that parity with \(v(H_a(x))\ge j+1-p\). Stop when \(x\ge a\). Compute C, d, T and e using x and continue to width e. The proof below ensures that the needed word already contains an integer at least a. [Executable worked examples](run_family.py) · [42 calculated classes](../../receipt-archives/2026-12-22-room-a-stripes/run-family.json).

| Address | Binary | Depth | Enter for even k | Enter for odd k | Transfer exception, even then odd |
| ---: | --- | ---: | --- | --- | --- |
| 10 | 1010 | 7 | 14 mod 32 | 27 mod 32 | 78, 59 mod 128 |
| 18 | 10010 | 12 | 1,012 mod 1,024 | 29 mod 1,024 | 2,036, 2,077 mod 4,096 |
| 26 | 11010 | 16 | 7,346 mod 16,384 | 9,063 mod 16,384 | 40,114, 25,447 mod 65,536 |
| 34 | 100010 | 21 | 391,112 mod \(2^{20}\) | 657,497 mod \(2^{20}\) | None |

[The named conclusions at 10 and 18](RunExamples.lean) are Lean theorems. The constants in the other two rows are computed examples. The full calculation for \(4\le n\le9\) compared all 64 applicable two-bit extensions through depth 71 with the earlier list.

## Why the rule works

**1. The term at 2 controls motion.** We have \(v(a)=1,\ v(a-2)=p\). For \(j>0,\ j\ne2,a\),
\[
 v(a-j)\le 1+\lfloor\log_2 j\rfloor .
\]
In fact the residue of a modulo \(2^u\) is 2 or in the upper half of the period when \(p<u\le n\), and a itself when \(u>n\). For \(u\le p\) use the residue of 2. An index j under half the period cannot agree except at 2 or a. [RunAddress](RunAddress.lean) handles the boundary digits too.

If \(k\ne k'\) have the same parity and \(s=v(k-k')\), then
\[
 \boxed{v(H_a(k)-H_a(k'))=s+1-p.}
\]
Indeed \(w_2(k)=2k(k-1)\) changes at order \(s+1\). Every other changing term has order at least \(s+j-2\lfloor\log_2 j\rfloor-1\ge s-1\) after division. The constant term is fixed. The special term wins since \(p\ge3\). At 0 and 1 the moment has order −1. At each step exactly one choice of the next bit gains the required digit. [RunShift](RunShift.lean) · [RationalLift](RationalLift.lean).

**2. The parent index is always at most two here.** Once \(v(H_a(k))\ge0\), comparison with \(b=k\bmod2\) forces \(v(k-b)=p-2\) and \(v(w_2)=p-1\). In \(V_a\) the term at 2 now has order \(-p-1\), while every other term has order at least −2. By the necessary [seed conditions](SeedOrders.lean), a seed must be at the stated depth d. [RunDepth](RunDepth.lean) proves \(d>n\). This reasoning uses the necessity direction alone.

The index at address 2 is at most one from depth two onward. Taking its right child at p gives index at most two at the first address \(2^p+2\). Adding another leading one means taking the right child at the first depth where the previous address appears. By the strict inequality above, that parent cannot already be a seed. Thus the right index remains at most two. Following the left child later cannot increase the index either. [RunCap](RunCap.lean) proves this induction. Now the converse in [RunRule](RunRule.lean) applies.

**3. The selected word fixes C.** At any qualifying k, \(a\le k\bmod 2^e\). Otherwise put \(b=k\bmod2^e<a\), \(r=\lfloor\log_2 a\rfloor\). By the binomial change estimate \(v\binom ka\ge e-r\). Substitution gives \(T\ge a-r-2\). The motion formula transfers at least that much precision to \(H_a(b)\). The following bound rules it out:
\[
 b<a\quad\Longrightarrow\quad v(H_a(b))<a-r-2 .
\]
For \(a\ge65\,536\) the [weighted central-row theorem](SmallerCut.lean) forces a to be odd in case of such high order. For smaller addresses [RunCheck](RunCheck.lean) and [RunTable](RunTable.lean) certify two witnesses per address. Each is at least a and fits its declared word. A shorter representative of that parity passing the test would have to be identical by the motion formula. At most 32 binomial terms suffice in any one witness. [The generator](run_rows.py) proposes numbers only. Lean checks the range, exact arithmetic and omitted terms.

Since the low word reaches a, subtraction of a needs no further borrow. Thus every extension has the same C. Two qualifying words in one parity would agree through the shorter width, forcing their C values, depths and widths to agree. Existence follows by lifting through \(3a+p\) bits, which more than suffices by the elementary bound on the order of a binomial coefficient. [RunBorrow](RunBorrow.lean) · [RunClasses](RunClasses.lean).

**4. The fourth extension.** Write \(c=(d+1)(d+2)/2\) and evaluate the finite expression
\[
 R(k)=w_a(k)+2^d\!\!\sum_{0\le j\le c,\ j\ne a}
           \frac{w_j(k)}{a+2^d-j}.
\]
This is the shortened polynomial at the right digit divided by the product of all other factors. When \(C+p+1=2d\), a transfer occurs exactly when \(v(R(k))\ge C+2\). If k changes at bit \(e+q\) for \(q\ge0\), R changes at precisely bit \(C+q\). The distinguished denominator at 2 has the same order after adding \(2^d\). All other terms again cost more. The whole falling product in the constant term changes at order at least \(C+q+1\) because every factor has order below e. Thus exactly one of four extensions vanishes to both further digits. [RunWeight](RunWeight.lean) · [RunValue](RunValue.lean) · [RightMotion](RightMotion.lean) · [RightLift](RightLift.lean).

## Why the two parities might always reflect

**Original argument, now verified.** The [21 computed pairs](../../receipt-archives/2026-12-22-room-a-stripes/run-family.json) have the same depth and width on both sides, with entry words adding to \(a-1\bmod2^e\). When a transfer word exists the two transfer words add to \(a-1\bmod2^d\). The family theorem above treats the parities separately. The [new joint proof](REFLECTION.md) links them. The original derivation follows.

Fix a qualifying k and let \(x=a-1-k\). Work first with the finite rational polynomials \(w_j(Y)\) and
\[
 U(Y)=\sum_{j<a}w_j(Y)/(a-j).
\]
The established [complement identity](MirrorLaw.lean), after cancelling factorials, is \(U(x)=U(k)+w'_a(k)\) for even a. Also \(w_a(x)=w_a(k)\) by reversing its a linear factors. Because the low e-bit word is at least a, all \(k-i,\ 0\le i<a\) have order at most \(e-1\). Consequently \(v(w'_a(k))\ge C-e+1\ge T+2\). By [the borrow bound](GapBorrow.lean), \(v\binom ka<e\), so \(T=C-d\le a-2\).

Choose a natural \(l\ge a\) congruent to x to sufficiently many bits, at least d. It suffices to have \(w_a(l)-w_a(x)\) of order at least \(C+2\), \(U(l)-U(x)\) of order at least \(T+2\), and \(w_2(l)-w_2(x)\) of order at least \(p+1\). Each follows by clearing a fixed denominator before polynomial subtraction. The tail of H after a costs at least \(a+1\), since \(j-v(j-a)\ge a+1\) for \(j>a\). Thus l has the same C, d, T and e as k and also qualifies. The two allowance parities are opposite. Uniqueness of the word on each parity now pairs the two entry words.

For the fourth extension suppose \(C=2d-p-1\). To precision \(C+2\), one has
\[
 R(k)\equiv w_a(k)+2^d H_a(k)-
 \frac{2^{2d} w_2(k)}{(a-2)(a+2^d-2)} .
\]
Indeed each other retained summand in the difference of the two linear sums has order at least \(2d-2\), by the denominator estimate of [RunAddress](RunAddress.lean) and \(j-2\lfloor\log_2 j\rfloor\ge0\). Include \(j=0\) separately using \(v(a)=1\). Omitted terms of \(2^dH\) cost at least \(d+j/2\) with \(j>\operatorname{tri}(d+1)\), hence at least \(2d\). The same reasoning applies to l. Finally
\[
 w_2(x)-w_2(k)=2(x-k)(a-2)
\]
has order \(p+1\), so the distinguished correction changes at order at least \(2d+1-p=C+2\). Hence the transfer decision is the same. Since both decisions use at most d input bits, this gives the proposed reflection at exactly the needed precision. No value of an infinite series at a negative allowance is used.

## Unresolved

The [joint proof](ReflectionLaw.lean) establishes reflection on this family. Address 138 is outside this family and [breaks the symmetry](MirrorControls.lean). The classification does not cover every possible descendant or decide whether an odd total can occur.
