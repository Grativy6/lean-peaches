# When one false alarm can settle the branch

[Reader](index.html) · [Comparison price](PRICE.md) · [Proof and replay](MAP.md)

## 1. Separate the two questions

For $n$ labeled runs, the number of subsets with at most k changes is $S_k(n)=\sum_{j=0}^k\binom nj$. The sender identifies the exact legal subset. All larger subsets share one warning. The warning adds one bit to the minimum fixed width exactly if $n>k$ and $S_k(n)$ is a power of two. We call this a hit.

Write $d(n)=v_2(S_{16}(n))$, $u=\lfloor\log_2 n\rfloor$. Lean sets the corresponding floor index at zero to 0. The hit at row 33 has $S_{16}(33)=2^{32}$, $u=5$ and $d-u=27$.

One question concerns the longest stretches of zeros in a finite recording. The other asks how often very strong divisibility can ever occur, with no cutoff on row size.

## 2. Turn a root into a recording

For any power-of-two allowance $k=2^m$, fixing the m low bits of n selects a branch. In that branch, $b$ prescribed zero bits in the count determine the next b input bits exactly. This is the earlier inverse theorem. It also supplies k distinct 2-adic roots by lifting every class to arbitrary precision.

At sixteen swaps, keep $W=1{,}048{,}578$ input bits of each of the sixteen root representatives. These correspond to $P=W-4$ count digits. For any $d\le P$, divisibility by $2^d$ means that n and its branch representative agree modulo $2^{4+d}$.

Suppose a positive n has highest bit at u. In its branch the bit at u must be 1. All following bits through position $d+3$ must be zero if $4+d>u+1$. Hence a run of L zeros directly after that 1 corresponds to the test $d=u+L-3$ for the row obtained by keeping the low $u+1$ digits. [ZeroRun](ZeroRun.lean) proves the equivalence with all size conditions explicit.

For each possible leading 1, [the screen](SixteenScreen.lean) tests whether any of the following L positions contain another 1. It excludes every incomplete window at the end of the prefix. All candidate positions can be tested at once by shifting integers and combining bits. For rows below $2^{1{,}048{,}572}$ the earlier stage bound rules out $d\ge P$, so nothing can hide beyond the last complete window.

## 3. Two sharp finite records

The [four flags](FourFlags.lean) at L = 21 are exactly

| Branch | Index u | Zeros after that 1 | d |
| ---: | ---: | ---: | ---: |
| 0 | 317,810 | 21 | 317,828 |
| 1 | 5 | 30 | 32 |
| 6 | 642,368 | 21 | 642,386 |
| 9 | 179,515 | 21 | 179,533 |

At L = 22 the only remaining flag is at index 5 on branch 1. Its row is 33. The three [runners-up](RunnerUp.lean) are named by exact root truncations, and their different indices guarantee different rows. None has a power-of-two count. The [uniform bound](NoEarly.lean) $d\le u+27$ is optimal. Removing row 33 improves it to $d\le u+18$, also optimal.

If x supplies d count zeros, a later same-branch hit with at least d zeros shares $4+d$ input bits. The [price comparison](PRICE.md) requires $256(u+16)<30a$ even before its quadratic term is considered. With $a=4+d\le u+31$, this is impossible. [NoEarly](NoEarly.lean) rules out every parameter choice in that price family using this evidence alone for every x in the interval.

## 4. A stronger result for the entire infinite tail

Call a row strong when $n>16$ and $d(n)\ge10u$. No early row is strong because $u\ge4$ and $10u>u+27$. Every hit other than 33 is strong by the earlier growth inequality $n^{16}\le2^{96}S_{16}(n)$ and the early interval theorem.

Assume two strong rows $x<y$ have the same remainder modulo 16. Write $u=\lfloor\log_2 x\rfloor$, $v=\lfloor\log_2 y\rfloor$. The branch law gives $2^{10u}\mid y-x$, and so $v\ge10u$. Also $u\ge1{,}048{,}572$.

The auxiliary pair in [the price argument](PRICE.md) has degree bound D, coefficient height $2^{L+1}$, m orders and a surviving derivative of order r. Direct evaluation gives a nonzero integer of magnitude at most

$$2^{D(u+3)+L+1+v+1}.$$

The power of two dividing that integer has exponent at least $\min(10v,10u(m-r))$. This time both bounds come from trailing zeros. The counts may have large odd factors.

### Nine fixed intervals

The sharper estimate from [TestZero](TestZero.lean) uses a Wronskian $A'B-AB'$ to guarantee $r\le1$. Each prescribed pair is nonproportional since otherwise at least fifteen roots force degree at least $15m>D$. Its Wronskian is nonzero at x. The certified size bound for its small samples puts every possible positive integral zero below the lower limit on x. A nonzero Wronskian forbids a simultaneous zero of the value and derivative of $A+yB$ at x.

For $\ell u\le v<hu$, the verified budgets require the list inequality, $D<15m$, the Wronskian bound, $3D+L+3\le1{,}048{,}572$, $D+1\le9\ell$ and $D+1+h\le10(m-1)$. The exact [nine comparisons](NineRanges.lean) are

| Lower ratio | Upper ratio, exclusive | m | D | L |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 11 | 11 | 88 | 101993 |
| 11 | 13 | 12 | 96 | 121249 |
| 13 | 17 | 14 | 112 | 164753 |
| 17 | 27 | 19 | 152 | 302633 |
| 27 | 48 | 30 | 241 | 377761 |
| 48 | 91 | 53 | 428 | 473100 |
| 91 | 173 | 100 | 816 | 499906 |
| 173 | 303 | 187 | 1556 | 496452 |
| 303 | 438 | 316 | 2711 | 484415 |

The fixed comparisons cover the whole range through $v<384u$ with room to spare.

### All greater ratios

For $v\ge384u$, choose $t=\lfloor v/(64u)\rfloor\ge6$. Use $m=64t$, $D=513t$, and coefficient height at most $2^{3428893t}$. Counting multiplicities gives $r\le2t+17$. Thus $m-r\ge62t-17$. [InfiniteRange](InfiniteRange.lean) verifies

$$513t(u+3)+3428893t+v+2\ \le\ \min(10v,10u(62t-17)).$$

This is again impossible for a nonzero integer. Combining both ranges proves [at most one strong row per branch](FirstFailure.lean), with no bound on n.

## 5. The consequence for the warning

Every non-halfway hit is strong. If a strong row exists, its entire branch reduces to one count test and the known hit at 33. [LongRuns](LongRuns.lean) proves that a strong row is recognizable in any sufficiently extended recording by a 1 at index $u\ge5$ and at least $9u+3$ following zeros. Changing precision cannot change the index once the marker is seen.

For a different measure of closeness write $S_{16}(n)=2^d w$. Except at 33 or a strong row, $w>2^{\max(0,6u-96)}$ when $n>16$. For large u this follows by combining $d<10u$ with the growth inequality. For small u it follows because $w=1$ would itself give a hit. Thus even this enlarged set has at most 17 members. [Duty](Duty.lean) and [Findings](Findings.lean) prove the exact statements.

## 6. A separate general finiteness law

For $k=2^m$ with $m\ge2$, only finitely many n have at least $q\lfloor\log_2 n\rfloor$ count zeros for a fixed integer $q$ with $2q>k+2$. In any branch a sufficiently large first example supplies the budget to exclude all large later examples. If no such first example occurs, the set is already bounded. There are only k branches. This proves [finiteness](NearMiss.lean) without an effective location for that first example.

At sixteen [Thin](Thin.lean) sharpens the eventual upper bound to

$$d(n)\le 9u+3884+\left\lfloor\sqrt{71604u+15108444}\right\rfloor.$$

This follows from the same exact payment test with e = 8, using $4+d(n)$ input bits. Every violation supplies at least $9u$ count zeros. A first positive violation on a branch can exclude all sufficiently distant violations. The resulting exceptional set is finite. This estimate and the separate count of at most sixteen strong rows have different conclusions.

## Unresolved

The new exclusion rule needs an actual qualifying witness. Nothing here guarantees one on any branch. Row 33 remains the sole known hit at sixteen swaps.
