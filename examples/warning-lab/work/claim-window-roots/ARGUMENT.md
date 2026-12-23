# A finite observation, an infinite branch and an actual hit

[Reader](index.html) · [Guide](README.md) · [Proof map](MAP.md)

## 1. The promise

Among n labeled runs an unguarded report must identify the exact subset of at most k changes. The guarded version adds a single shared overflow answer when a larger subset is possible. A hit therefore means

$$n>k,\qquad S_k(n)=\sum_{j=0}^k\binom nj = 2^b$$

for some natural b. At $2k+1$, complementing subsets pairs each legal answer with a violation. This gives the first hit. Write $F_k(X)=k!S_k(X)$ for the monic integer polynomial obtained with falling factorials.

A binary root means a root of F in the 2-adic integers. One way to picture a 2-adic integer is a compatible sequence of low binary digits, available at every finite precision. A root need never arise from a finite natural run count.

## 2. Which roots are actually counted?

For each positive k, the existing finite search tries to certify stable branches at a requested precision B. Each branch records an initial residue and the number of zero bits required in the count. Once stable, each additional zero bit determines one further input digit. An unfinished branch means the search has not supplied the certificate.

[Cells](Cells.lean) and [CountBoth](CountBoth.lean) prove the equality of the number of certified branches and the number of distinct binary roots whenever the whole search succeeds.

- Take a root z and any desired number of input and output digits. Truncate z with enough extra bits to pay for the factors of two in k!. Evaluating at this ordinary integer preserves the needed congruence for F. After stripping k!, the integer count has the requested zeros. The verified search covers such a representative, so the root belongs to a branch. Two roots in the same branch agree through arbitrarily many digits by stable lifting. They coincide.
- Conversely, every stable branch supplies arbitrarily accurate divisibility witnesses. Nested closed sets in the compact binary integers supply a root with the starting digits. One further output bit beyond B makes the branch labels individually indispensable. If two labels gave the same root, a sufficiently long truncation would belong to both shortest endings. Their uniqueness forces the labels to coincide. The earlier label-count theorem rules out duplicates.

The result holds at every successful precision. The number of positions in a period, a weighted sum of the branches, is a different quantity. At three swaps that sum is 17, but the exact root count is three.

## 3. Why the first possible loss is two

A repeated binary root would make both F and its derivative vanish to every requested precision. The earlier critical-point theorem would then force unbounded growth of the number of matching positions. A successful search gives a constant count at all greater precisions, excluding such a repeated root. [Decision](Decision.lean) proves both directions of this link between success at some depth and simplicity of all binary roots.

Remove a root a from a monic polynomial by writing $F=(X-a)Q$. Then $F'(a)=Q(a)\ne0$. The resultant product rule and the sign in the discriminant give

$$\operatorname{disc}(F)=Q(a)^2\operatorname{disc}(Q).$$

[LinearStep](LinearStep.lean) derives this with Mathlib’s discriminant. If the product is a square, $Q(a)$ divides its square root by integral closedness. This justifies cancellation even when the factor has many twos.

After stripping every distinct binary root once, we have a monic factor with no binary root. Its degree is exactly the deficit between k and the root count. Degree zero leaves a square discriminant. Degree one would produce another root. Degree two forces a nonsquare. Indeed, for $X^2+bX+c$ with discriminant $s^2=b^2-4c$, two divides $(s-b)^2$. Since two is prime in the binary integers, it divides $s-b$. Writing $s-b=2z$ then gives $4(z^2+bz+c)=0$. Cancellation supplies a root. [QuadraticTest](QuadraticTest.lean) and [MissingPair](MissingPair.lean) check each of these steps.

The conclusion has three alternatives. All k roots are present and the discriminant is a square, exactly two are missing and it is a nonsquare, or at least three are missing. In particular a nonsquare rules out a full list. A square cannot force full splitting on its own. Outside the counting family, [SquareControl](SquareControl.lean) checks the monic cubic $X^3-3X+1$. It has discriminant 81 and already has no root modulo two.

## 4. Why one late hit earns one root

Write $\ell=\lfloor\log_2 k\rfloor$, $c=k(\ell+2)$, $w=c+k$, $Q=(3w+4)2k$ and $T=Q+2w+2$. At a hit x with $u=\lfloor\log_2 x\rfloor\ge T$, the previous small-certificate argument makes F prime as an integer polynomial. It gives a nonzero integer of magnitude less than $2^Q$ of the form $AF+BF'$ for polynomials A and B. Since $2^{ku-c}$ divides $F(x)$, we have

$$ 2^{2Q}\mid F(x),\qquad 2^Q\nmid F'(x). $$

In the 2-adic norm this implies $|F(x)|_2<|F'(x)|_2^2$. Hensel’s lemma supplies a nearby root z. Taylor expansion and the strict slope inequality give $|F(x)|_2=|z-x|_2|F'(x)|_2$, so z shares at least Q low bits with x. [Arrival](Arrival.lean) establishes this precision explicitly.

Above the threshold in the next section, two distinct hits sharing those digits would be impossible. The root assignment is therefore injective. In particular a binary root is a place a later hit *could* occupy. The argument has no converse establishing occupancy.

Even without a successful early search the same small constant proves that the pair F and F′ cannot both vanish modulo $2^Q$ anywhere. The prior critical-digit lemma forces a successful zero census by depth $2(\ell+Q)$ if such a late hit exists. [Certified](Certified.lean) uses an optional first precision, with that proved depth as fallback. A failure there rules out late hits. This gives a finite procedure for bounding their **number**, with no practical runtime promised for that final depth.

## 5. How the proof bought a shorter interval

Previous work compared hypothetical hits by a small auxiliary polynomial. The earlier estimate used a single coefficient height at every reduction step. A monic polynomial has leading coefficient one. The coefficients immediately below it cost much less than the old estimate. [Taper](Taper.lean) proves

$$ |[X^i] F_k| \le (2k^2)^{k-i}\qquad(0\le i\le k). $$

For the induction keep the same bound on the falling product. With $R_j=2j^2$ and $b=j-i$, the two recurrences at the next step cost at most $R_j^{b+1}+(2j+1)R_j^b\le R_{j+1}^{b+1}$. The top coefficient is dealt with separately.

Use $p=2\ell+3$ and $R=2^p\ge2k^2$. To reduce a polynomial of degree at most d, bound coefficient i by $H R^{d-i}$. Subtracting a multiple of F cancels the leading term and at most doubles this bound. Lowering the degree by one costs one further factor R. Thus $2R$ per step is sufficient. [Weighted](Weighted.lean) proves the result for the entire reduction.

[NewPairs](NewPairs.lean) uses the new bound in the coefficient-list collision argument. Put $K=(13k+1)(p+2)+2$, $H=\lfloor7K/2\rfloor+1$, $d=13k$ and

$$V=\max\{T,\ 8K,\ d+2H+2d(\lfloor\log_2 d\rfloor+3)+3\}.$$

[SmallerBills](SmallerBills.lean) and [Reassigned](Reassigned.lean) check the ensuing two size comparisons. If two hits $x<y$ share Q bits, the visible derivative forces $2^{(k-1)u}\mid y-x$. For $\lfloor\log_2 y\rfloor<4ku$ use a fixed pair with 20 vanishing conditions and degree $13k$. The Wronskian cannot vanish at x. For a larger y use an auxiliary pair scaled to the ratio of the two binary lengths. In both cases one obtains a nonzero integer smaller than a power of two dividing it.

[Thresholds](Thresholds.lean) proves that for all $k\ge16$ the new V is no larger than the previous budget, and $V=T$ exactly for $k\ge35$. The simpler sufficient inequality $V\le14kw$ works uniformly. The integer 13 already fails to dominate V at sixteen. This proves optimality for that comparison of thresholds only.

## 6. The overlap at 46

The earlier exponent was 1,552,624. The new one is 102,674. At 16 bits the finite census finds 44 branches. The count of 1,224 matching positions in a period of 2,097,152 is a useful independent diagnostic. The 44 branches imply exactly 44 binary roots, hence at most 44 hits from row $2^{102674}$ onward.

The first 17 stages on each of those branches cover every candidate below $2^{131075}$. Among 748 positions, 156 have no possible overflow. Six name the same halfway hit, 93. The other 586 fail the remainder test modulo $2^{17}-1$. A power of two must leave one of $1,2,\ldots,2^{16}$, restricted to powers of two. [FortySix](FortySix.lean) proves the finite interval and combines the two ranges. [Crossing](Crossing.lean) expresses the resulting bound with ordinary binomial coefficients.

A separate derivation computed the whole short period, recovered the branches and used a derivative of the monic polynomial to lift roots. The Lean program used count differences. The two paths agreed on all 748 positions, including every bit of the largest representatives.

## Unresolved

The proof does not decide whether there is another hit at 46 or classify the zeros of every member of the family. No general two-root limit on the deficit has been established. The two colored columns and their exceptions in the reader are measured patterns only.
