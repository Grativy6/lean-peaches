# How two readings lead to a million-bit test

[Open the experiment](index.html) · [Main statements](README.md) · [Lean source map](MAP.md)

## 1. What exactly is a hit?

In $n$ labeled runs, report exactly which positions changed when at most $k$ changed. There are

$$S_k(n)=\sum_{j=0}^k\binom nj$$

possible legal reports. All larger sets share one warning. Adding the warning raises the minimum fixed width exactly when overflow is possible and every old code is occupied. In the existing Lean model this is

$$\operatorname{Extra}(n,k)\quad\Longleftrightarrow\quad n>k\quad\text{and}\quad S_k(n)=2^b\text{ for some natural }b.$$

Complementation gives the first hit at $n=2k+1$. At that row exactly half the subsets are legal. We want to find any later hits, including very large ones.

## 2. Which bits can a straight line predict?

Take $k\ge2$, $p=2^m\le k<2p$, $Q=p2^a$. From the two readings $A=S_k(r)$ and $B=S_k(r+Q)$ form the slope $D=B-A$. For all natural $r,t$,

$$\boxed{S_k(r+Qt)\equiv A+tD\pmod{2^{2a+2}}.}$$

The exponent is optimal for this forecast on every tail of starting positions. When $k=p$, at $t=2$ the actual value is exactly the forecast plus $2^{2a+2}$ modulo $2^{2a+3}$. The first unearned digit flips, every time. For zero or one permitted swap the count is exactly linear.

### The cancellation

Write $F(n,j)=S_j(n)$. Let $\Delta$ subtract the current value from the value $Q$ rows later. Let $L$ lower the column by $p$, returning zero below column $p$. The previously checked pulse identity gives

$$E F=(\Delta-2^a L)F\equiv0\pmod{2^{a+1}}$$

in every column $j<2p$.

Both operations preserve Pascal addition and a constant zeroth column. [PascalError](PascalError.lean) proves a little more. If an integer Pascal array $G$ has its initial entries **strictly below** column $j$ divisible by $c$, then $(EG)(n,j)$ is divisible by $c2^{a+1}$. To prove it, subtract $G(0,0)F$, which makes column zero vanish. Drop that zero column and induct on the column index. The original entry at $j$ contributes a constant that disappears when taking the difference.

Apply this to $G=EF$. Because $L^2$ vanishes below column $2p$,

$$\Delta^2 F=E^2F+2^{a+1}L(EF).$$

Both terms are multiples of $2^{2a+2}$. The two copies of the cross term combine and give the extra factor of two. Consecutive slopes therefore agree at this precision. Adding them gives the forecast. See [Curvature](Curvature.lean) and [TwoReadings](TwoReadings.lean).

### Why one more digit fails

At column $p$ put $L'$ for the shift by $p/2$. Subtract $2^{a+1}L'F$ from $EF$. Below $p$ the result is precisely the error for the same step written as $(p/2)2^{a+1}$, so it is divisible by $2^{a+2}$. Its zeroth column is zero. The scaled Pascal result at column $p$ makes its difference vanish modulo $2^{2a+3}$. What remains is

$$\Delta^2 S_p(n)\equiv 2^{a+1}\Delta S_{p/2}(n)\equiv2^{2a+2}\pmod{2^{2a+3}}.$$

This proves the forced flip. For larger $k$ below $2p$, consecutive curvatures differ by the curvature in the preceding column. If every curvature from $r$ through $r+k-p$ vanished at the next precision, taking successive differences would give zero at column $p$. So in that short interval at least one starting row fails the extra digit. This proves optimality for the given straight-line rule. It does not limit arbitrary nonlinear predictors.

## 3. A complete finite search

Let $w$ be the smaller of $2a+2$ and the minimum number of bits representing the $A$ legal replies at row $r$. Equivalently $w$ is the smaller of $2a+2$ and $\lceil\log_2 A\rceil$. A hit at any later row in this progression has count a power of two at least $A$, hence divisible by $M=2^w$. The choice of $w$ grows with the count, including for even allowances.

We solve $A+tD\equiv0\pmod M$. Set $g=\gcd(M,D)$. If $g$ fails to divide $A$, reject the entire progression. Otherwise all surviving step numbers have one remainder modulo $M/g$. Bézout's identity supplies it, and cancelling the gcd proves uniqueness. The modulus is a power of two. If it fixes $e$ digits and the remainder is $u$, then $u$ and $u+2^e$ both work. They disagree on the next digit. [LinearClass](LinearClass.lean) and [Route](Route.lean) prove both directions and this sharpness statement.

[Scan](Scan.lean) follows that one smaller progression whenever $e>0$. If $e=0$ it splits the step numbers into even and odd. The input precision increases at least once per recursion. When at most one row is left, the actual count must equal two raised to its own floor logarithm. Every rejection is justified by a necessary condition. Every emitted row passes the full power test.

[FindAll](FindAll.lean) starts one progression for every residue in the first $p$ consecutive rows. The output of **between k first upper** is exactly the hits on the interval from first inclusive to upper exclusive, assuming first exceeds k. Starting just after halfway and ending at the earlier odd divisor limit gives every later hit for each fixed odd $k\ge3$.

[Verified](Verified.lean) evaluates those lists in the kernel through 63. Only the three-swap list is nonempty, and it contains 23. With two swaps the interval up to 90 exclusive is empty after halfway, while raising the upper endpoint to 91 includes 90. The broader executable scan through 257 is separate from the kernel evaluations.

## 4. When a finite observation gives an infinite guarantee

Suppose $D$ contains exactly $v$ twos, with $v\le 2a$. The slope at every other starting point on the progression agrees modulo $2^{2a+2}$. On doubling $Q$, the slope is twice $D$ plus a multiple of $2^{2a+2}$. The doubled slope therefore has exactly $v+1$ twos. This persists under all further doublings and shifts along the progression.

For distinct step numbers $x,y$, write their difference as an odd number times $2^j$. Add that odd number of doubled slopes, each equal to $2^{v+j}$ modulo $2^{v+j+1}$. Thus

$$v_2\bigl(|S_k(r+Qx)-S_k(r+Qy)|\bigr)=v+v_2(|x-y|).$$

The first $v$ reading digits are fixed. Any target sharing those digits determines a unique step remainder modulo $2^b$ from its first $v+b$ digits. This works for every $b$. The decoder starts at zero and tests whether to add $2^j$ at stage $j$. [Stable](Stable.lean), [FullBranch](FullBranch.lean), [Continue](Continue.lean) and [JumpSize](JumpSize.lean) give the proofs.

At $k=7,r=87,Q=128$, the slope has ten twos and $2a=10$. Exactly one step below $2^b$ produces a count divisible by $2^{10+b}$ for every $b$. At $b=2$ this says $t\equiv1\bmod4$.

One place outside the hypothesis, take $k=3,r=1,Q=2$. The first three counts are $2,8,26$. The slope has one two although $2a=0$. Steps 0 and 2 give the same last three digits. This is a counterexample to the blanket relaxation of the condition.

## 5. Obtaining the long endings without storing them

For $k=p=2^m$ the slope has exactly $a$ twos on every progression of step $p2^a$. Starting with a row whose count has $a$ zeroes, use the two readings to increase this to $2a+2$ zeroes. Exactly $a+2$ more input digits are determined. Once the common factor is removed the slope is odd. The update $u\mapsto u(2-Du)$ for an inverse squares its error $1-Du$. [Double](Double.lean) checks the modular update on natural numbers.

Starting with $a_0=0$ gives $a_j=2^{j+1}-2$. For a low input remainder $i<p$, [Climb](Climb.lean) constructs a representative $R_{j,i}$ with

$$2^{a_j}\mid S_p(n)\quad\Longleftrightarrow\quad n\bmod 2^{m+a_j}=R_{j,n\bmod p}.$$

The construction uses two exact counts at each stage. The computation has 19 stages at the last displayed precision. The integers used at later stages are much larger than those at earlier stages.

There is also a sparse description of **every** hit for these allowances. Put $Q_j=2^{m+a_j}$ with $m>0$. For $Q_j\le n<Q_{j+1}$ we have $2S_p(n)\ge2S_2(n)>n^2\ge2^{2m+2a_j}$. A power of two this large is divisible by $2^{a_{j+1}}$. It follows that $n$ itself equals one of the $p$ calculated representatives at the next stage. [Bands](Bands.lean) proves at most $p$ hits per band, and every possible hit is covered by a band. This leaves infinitely many bands.

## 6. The finite sixteen-swap result

For a second hit at sixteen, [MillionBits](MillionBits.lean) first eliminates rows below $2^{28}$ with the interval search. At each later step the lower bound on $n$ forces the count past a power of two. A hit must be divisible by that power. The smallest calculated ending then raises the lower bound on $n$.

| Stage | Forced trailing zeroes of the count | Lower bound on the run number |
| ---: | ---: | ---: |
| 7 | 254 | $2^{255}$ |
| 10 | 2,046 | $2^{2046}$ |
| 13 | 16,382 | $2^{16378}$ |
| 16 | 131,070 | $2^{131070}$ |
| 19 | 1,048,574 | $2^{1048572}$ |

The power-of-two lower bound at the last stage is best possible for that divisibility condition. Branch 4 supplies a qualifying row below $2^{1048573}$. That does not imply it is a hit.

Now write $P=2^{1048578}$. Every second hit has the form $R_{19,i}+Ph$ for some $i<16$ and $h\ge0$.

## 7. Which question catches the counterfeit?

Modulo $2^t-1$, $t\ge2$, a power of two reduces to $2^{b\bmod t}$, so its remainder has exactly one set bit. When the modulus is coprime to every integer from 1 to $k$, the entire count may be evaluated at the reduced row. Indeed

$$(j+1)\left(\binom nj+\binom n{j+1}\right)=(n+1)\binom nj.$$

Cancel $j+1$ modulo the chosen modulus and induct on the column. [HighGate](HighGate.lean) proves that the resulting test captures exactly whether *some* power of two could have produced the residue.

For $t=17$, $P$ reduces to 2. [The checked short table](SmallGate.lean) and its four proof batches give exactly one survivor for $0\le h<586$, namely $i=13,h=585$. [FirstSurvivor](FirstSurvivor.lean) proves it is the least natural row passing these two tests, then proves that it is a counterfeit.

| Measurement | Reduced run count | Remainder of the legal count | What it permits |
| --- | ---: | ---: | --- |
| Modulo 131,071 | 101,844 | 2,048 | Exponent 11 modulo 17 |
| Modulo 127 | 111 | 17 | No possible power of two |

This excludes every second hit with $n<586P$. The original hit at 33 remains. No numerical calculation in this chapter excludes every $h\ge586$.

The auxiliary number-field search is outside these statements. No table derived from its conjectural output is an assumption of the proofs.
