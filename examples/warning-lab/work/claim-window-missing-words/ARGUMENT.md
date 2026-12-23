# When does each reading stand for a different root?

[Overview](README.md) · [Proof map](MAP.md)

## 1. Three sets that can differ

For allowance k let $S_k(n)=\sum_{i=0}^k\binom ni$. A genuine hit has $n>k$ and $S_k(n)$ a power of two. Its extra answer pushes the fixed-width report into one more bit. This question is distinct from passing a divisibility test.

* The ordinary support at width L, depth d and lower cutoff N consists of all low L-bit addresses of rows $n\ge N$ satisfying $2^d\mid S_k(n)$.
* The root image consists of the low L-bit addresses of actual zeros of $P(X)=k!\sum_{i=0}^k\binom Xi$ over the 2-adic integers. A root supplies compatible addresses at every depth.
* A square-fit reading renames the address. At $k=2m$ with m odd, the previous digit theorem proves the renaming is bijective at every width. More precisely, use the integer fit H at $x=2n-k+3$. Its fixed ending is $t=2m-v_2(m!)$ zeros preceded by a one. Retain the next L bits above those t + 1 bits. This gives equal readings exactly for rows congruent modulo $2^L$.

A faithful reading requires that ordinary support equal the root image and that the projection of roots be injective. We check both directions for every pair of widths and depths. Precision zero is allowed in Lean.

## 2. Joining the two rooms

For any positive k, write $q=1+v_2(\operatorname{Res}(P,P'))$. Room A established that this resultant is nonzero and the first q bits separate the roots. Let $J=\max(q,L)$ and $f=v_2(k!)$. The following condition suffices for the ordinary support to equal the projected root set at width L.

$$d+f\ge q+J.$$

Given an ordinary row passing the test, $P(n)$ is divisible by $2^{q+J}$. The derivative cannot also be divisible by $2^q$, since that would force $2^q$ into the resultant. Hensel’s lemma gives a root z with the exact distance identity

$$|z-n|_2\,|P'(n)|_2=|P(n)|_2.$$

Hence z agrees with n through at least J places. This proof keeps the derivative cost q fixed as L grows.

In the other direction, take any root z and read its first $d+f+L$ places as an ordinary nonnegative integer. Its cleared polynomial value is divisible by $2^{d+f}$, more than enough to cancel the factorial. To move the representative past any chosen cutoff add a sufficiently large multiple of both the address period and the period of the count modulo $2^d$. This explains why changing the cutoff cannot remove a short reading.

At $L\ge q$ the number of supported readings for $k=2m$ with m odd is now exactly the root count. [carry_count](OneToOne.lean) states the accounting equality with Room A’s total loss. The stripe condition at address 10 removes at least two for the applicable endings, including 14 and 46 modulo 128. The sharper small widths below are certified separately.

## 3. Shorter certificates

Choose p with $k<2^{p+1}$ and put $Q=2^{p+s}$. At each ordinary address r take $A=S_k(r)$ and $\Delta=S_k(r+Q)-A$. The earlier two-sample theorem gives

$$S_k(r+Qu)\equiv A+u\Delta\pmod{2^{2s+2}}.$$

For $d\le2s+2$, the address is occupied precisely when $\gcd(2^d,\Delta)$ divides A. The [finite sieve](ExactSieve.lean) uses the earlier linear-congruence solver for sufficiency. A separate test lets the proof refine just the classes that survived an earlier check.

If $v=v_2(\Delta)\le2s$ and $2^v\mid A$, the address r has a continuation at every depth. The underlying stable-slope rule detects the next input bit whenever the count precision increases by one. Specifically, at depth $d\ge v$ two rows in that class must agree through $p+s+d-v$ row places. A pair with exactly that agreement can be produced by adding $2^{p+s+d-v}$ to a suitable lift. Both then pass depth d and disagree at the next place.

| k | Coarse test | Permanent representatives | Last common width at the deep test |
| ---: | --- | --- | --- |
| 14 | p = 3, s = 5, d = 12 | 12 addresses at 8 bits, largest v = 9 | d − 1 for d ≥ 12 |
| 46 | p = 5, s = 5, d = 11 | 44 addresses at 13 bits, largest v = 16 | d − 3 for d ≥ 16 |

At the first five digits for 14 and the first nine digits for 46 the persistent representatives are all different. Those same counts are upper bounds on the root sets from Room A’s missing-pair result. Thus they exhaust the roots. Just one place earlier only 11 and 43 different root labels respectively remain. The sequence of last faithful widths at 46 for d = 11, 12, 13, 14 and 15 is 9, 9, 10, 11 and 12. The proof checks the intermediate classes and supplies two separate rows at the very next width.

## 4. The deceptive totals

The projected root labels are always a subset of the ordinary readings. Consequently the observed total equals the root count exactly when the number of extra readings equals the number of roots lost to mergers. Both numbers can be positive.

At 46 and L = 7, root addresses 37 and 293 modulo 512 agree modulo 128. Their common reading is 109. The ordinary address 10 gives 118. This latter label survives d = 10 and has no underlying root. At d = 11 the count falls to 43. At that depth two additional reading digits restore the correct 44.

The formal [classification](FalseTotals.lean) is exhaustive. For widths at or above the minimum that separates roots, the upper and lower endpoint arguments apply. For shorter widths use monotonicity in d and the [finite evaluations](ShortCuts.lean) where the totals cross. A width below four at 14 or six at 46 cannot have enough distinct labels. This leaves precisely the twelve false matches listed in the reader.

## 5. Distinguish actual hits

At 46, the earlier initial scan shows that any hit other than 93 must satisfy $n\ge2^{131075}$. Therefore its legal count, at least n + 1, is divisible by $2^{101939}$ because it is a power of two. This is a hypothesis about a hit, not a consequence of size alone.

Two later hits with the same nine-digit reading have the same low nine address bits. At that divisibility the certified window extends through 101,936 places. No split is possible between the two widths since the projecting map is surjective between equal finite cardinalities. Thus those two hits agree modulo $2^{101936}$. The earlier Lean theorem Window.Roots.earlier_suffix in Reassigned.lean forbids two ordered hits with that agreement once the smaller row’s binary logarithm reaches 102,674. The initial scan covers that threshold. [LaterLabels](LaterLabels.lean) proves injectivity for all such hits.

At an actual later hit with $S_{46}(n)=2^b$, the earlier square approximation supplies the fitted value as the floor of $\sqrt{4^{46}2^{46}46!\,2^b}$ plus zero or one. The known trailing order 27 puts the next nine digits immediately above the first 28. The rounding correction leaves that quotient unchanged. [FromExponent](FromExponent.lean) lets a reader obtain the same label from b.

### How long can a different row imitate 93?

The halfway count at 93 is $2^{92}$. In its progression the measured slope has order 15 and the base address width is 13. At depth 92, rows on this branch therefore agree through $13+92-15=90$ places. At depth 93 the next bit must change. The stable progression keeps furnishing arbitrarily late witnesses matching through 90 places at every stronger finite test. The corresponding calculation at 14 gives $8+28-9=27$.

At 46 the reader first asks for nine digits. If they read 101, only digit 91 is needed next. One identifies 93. Zero selects the other label. The catalogue keeps 44 labels for the branches plus a distinguished label for 93. Six bits are necessary for preserving this whole catalogue, even beyond an arbitrary cutoff on the divisibility witnesses. For true hits alone we have a six-bit upper bound.

## Unresolved

A shorter set of nonconsecutive questions might separate all 45 catalogue labels. Nor do these results determine which of the 44 possible later labels, if any, are actually used by a hit. The nine-digit map is an injection on the later hits, not a proof that any exist.
