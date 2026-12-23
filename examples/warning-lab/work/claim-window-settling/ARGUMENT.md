# Can a meter tell you whether its memory bill will ever settle?

[Experiment](index.html) · [Results](README.md) · [Proof inventory](MAP.md)

## 1. The two questions

With $n$ labeled positions and allowance $k>0$, the legal count is

$$S_k(n)=\sum_{j=0}^k\binom nj.$$

A single shared overflow warning costs one more bit exactly when $n>k$ and the count is a power of two. We call that a hit.

The observer sees $S_k(n)$ modulo $2^b$ for $b>0$. Write $m=\lfloor\log_2 k\rfloor$. The earlier trace theorem identifies futures precisely by positions modulo $2^{m+b}$. Let

$$R_b(y)=\#\{n<2^{m+b}:S_k(n)\equiv y\bmod 2^b\}.$$

Given the public reading $y$, recovering the entire future at that precision needs at least $\lceil\log_2 R_b(y)\rceil$ private bits, and that many suffice. Every residue occurs in this model. The private price measures restarting the meter. A count of futures is a different quantity from a count of hits.

A stream $y_b$ gives compatible readings, so $y_c\equiv y_b\bmod 2^b$ whenever $c\ge b$. It **settles** if some finite precision $B>0$ fixes the number of futures on every refinement. There must be a constant $c$ such that for all $b\ge B$ and all $x\equiv y_B\bmod 2^B$, we have $R_b(x)=c$. This is stronger than checking only the given continuation.

## 2. An unresolved reading has a minimum size

Let $z$ count zeroes in the usual binary spelling of $k$, omitting leading zeroes. Define

$$L_k(b)=2^{\lceil b/2\rceil}+2^z.$$

The earlier tree tests a proposed reading by refining the low digits of the row index. At depth $a$, one branch consists of $r+Qt$ with $Q=2^{m+a}$ and $0\le r<Q$. Two counts give the intercept $A=S_k(r)$ and slope $D=S_k(r+Q)-A$. The two-reading theorem gives

$$S_k(r+Qt)\equiv A+Dt\pmod{2^{2a+2}}.$$

Take the branch at $a=\lfloor b/2\rfloor$ on any unresolved path. The period guarantee implies $2^a\mid D$. If the slope has $v$ factors of two with $v\le\min(b,2a)$, the stable test would already have closed this branch. Thus $v\ge b$. A mismatch of $A$ with $y_b$ through $b$ digits would also close it. Consequently the entire branch gives the requested reading. It contributes exactly $2^{b-a}$ positions within a period.

These positions are separate from the **mixed** positions, the old futures that send one extension to each side when another digit is revealed. A mixed position on this branch would force $D$ to have exactly $a$ twos by the earlier response identity. We already have at least $b>a$. The mixed contribution is always $2^z$. Adding gives the lower bound $L_k(b)$. See [Unknown](Unknown.lean) and [Lower](Lower.lean).

### The four equivalent tests

[Dichotomy](Dichotomy.lean) proves that for every compatible stream the following statements are equivalent.

1. Some finite tree returns an answer.
2. The reading settles on a whole neighborhood.
3. The counts along the supplied stream are bounded.
4. At some positive precision, the count is strictly below $L_k(b)$.

The tree's soundness gives 1 to 2. The finitely many earlier readings give 2 to 3. The line grows without bound, giving 3 to 4. The unresolved-path argument gives 4 to 1. The last inequality must be strict.

## 3. How the polynomial recognizes the obstruction

For an integer polynomial representation, multiply the counter by $k!$. Define $T_0=P_0=1$ and

$$T_{j+1}=(X-j)T_j,\qquad P_{j+1}=(j+1)P_j+T_{j+1}.$$

[Cleared](Cleared.lean) proves $P_k(n)=k!S_k(n)$, monicity, degree $k$, and the divisibility of the first-order Taylor remainder by the square of the step.

A stream never settles if and only if for every $q$ there exists a natural $r$ with

$$P_k(r)-k!y_q\equiv0\pmod{2^q},\qquad P'_k(r)\equiv0\pmod{2^q}.$$

For necessity take a failing tree at depth $B=2(m+q+1)$. At its middle branch the change in the cleared polynomial is divisible by $2^B$. Write the input step as $2^a$ with $a=m+B/2$. Its square is also divisible by $2^B$. Taylor's formula forces $2^aP'_k(r)$ to be divisible by $2^B$. This gives the desired $q$ digits in the derivative as well as the level.

For sufficiency let $p=v_2(k!)$, choose any positive $t$ and put $a=p+t$. At precision $2a$ a simultaneous solution makes the cleared polynomial constant to that precision on its whole class modulo $2^a$. Removing $k!$ leaves $b=p+2t$ digits of agreement in the original count. Already below $2^b$ there are $2^t$ distinct positions of that class. This contradicts any uniform bound as $t$ grows. See [Critical](Critical.lean) and [Equivalence](Equivalence.lean).

### How many obstructions?

A compatible stream is one 2-adic integer $y$. The space of 2-adic integers is compact. Requiring an equation at one finite precision gives a closed set. The nested nonempty sets of simultaneous approximations above therefore have a common point $x$ with

$$P_k(x)=k!y,\qquad P'_k(x)=0.$$

Conversely reduce such a point at each finite precision to get the natural witnesses. [Readout](Readout.lean) and [Exceptional](Exceptional.lean) prove both directions. Each exceptional value needs its own critical point. Since the nonzero derivative has degree $k-1$, there are at most **$k-1$** exceptional streams, counting identical digit sequences only once.

## 4. Two paths attain the bound

At three swaps $6 S_3(x)=x^3+5x+6$. Begin with $z_0=1$. Given $z_j$ whose $3z_j^2+5$ is divisible by $2^{j+3}$, retain $z_j$ if one more digit is already zero. Otherwise add $2^{j+2}$. This toggles exactly the next required digit of the derivative and keeps $z_j$ odd. Define $y_b=S_3(z_b)\bmod2^b$. [Centre](Centre.lean) proves compatibility.

For odd $n$, use

$$6(S_3(n)-S_3(z))=(n-z)(3z^2+5)+(n-z)^2(n+2z).$$

Take $z=z_b$. The linear term vanishes modulo $2^{b+1}$, and $n+2z$ is odd. Thus equality of the readings is equivalent to $n\equiv z\bmod 2^{\lfloor b/2\rfloor+1}$. Those odd rows provide $2^{\lceil b/2\rceil}$ futures. The even rows are precisely the mixed positions, one per reading for $k=3$.

[SharpLine](SharpLine.lean) gives $R_b(y_b)=1+2^{\lceil b/2\rceil}$ at every positive precision. Its private price is $\lceil b/2\rceil+1$. [Mirror](Mirror.lean) reflects the input modulo the period and the reading to $2-y_b$ modulo $2^b$. The two counts coincide. The two streams already differ at $b=2$. The degree bound leaves no room for a third. [TwoStreams](TwoStreams.lean) proves the exact classification.

## 5. Why freezing the reading changes its future

For a fixed natural target $y$ put $F=P_k-k!y$. A nonzero integer resultant $D=\operatorname{Res}(F,P'_k)$ supplies a Bézout identity. Simultaneous divisibility at a row implies the same divisibility of $D$. Taking $q=v_2(|D|)+1$ rules it out. The tree therefore returns a count by $2(m+q)$ digits. [Deadline](Deadline.lean) gives this sufficient bound. A zero resultant alone does not demonstrate an exceptional 2-adic value.

If $k=p$ is prime, reduce $F$ modulo $p$. Its last falling factorial is all that remains. The result is the product of $X-i$ over all $p$ distinct residue classes. Its derivative vanishes at none of these roots. The resultant is nonzero modulo $p$ and hence nonzero over the integers. [PrimeLevel](PrimeLevel.lean) proves settling for every fixed nonnegative integer target at every prime allowance.

In particular a fixed 378 and the special path agree through all fifteen initial bits. They first give different readings at sixteen bits. The restart costs still agree through seventeen bits. At eighteen bits the special path needs ten private bits, while the fixed reading needs eleven. All refinements of that eighteen-bit fixed reading retain 1,025 futures. The special path reaches that same count for two more precisions before growing again.

[Continuation](Continuation.lean) goes further. At any allowance and finite reading $r\bmod 2^b$, consider $k$ distinct whole numbers with that same ending. At most $k-1$ can be exceptional. Thus some integer below $k2^b$ extends the visible digits and settles. Even a full record of the compatible positions at every earlier precision cannot by itself certify indefinite growth. The proof for an exceptional path uses the rule generating the later digits.

## 6. One and three steps past an odd prime

Let $k=p+h$ where $p$ is an odd prime and $0\le h<p$. The cleared polynomial satisfies

$$P_{p+h}\equiv\left(\prod_{i=0}^{p-1}(X-i)\right)P_h\pmod p.$$

If the zero-level resultant vanished, a repeated root in characteristic zero would force a positive-degree monic integer square factor $g^2\mid P_k$. This follows from the minimal polynomial of the integral root and the product rule. [Repeated](Repeated.lean) proves this factor argument and the reduction identity.

For every representative $i$ from 0 through $p-1$, $P_k(i)=k!2^i$ contains exactly one factor of $p$. A root of $g$ modulo $p$ would supply two factors, which is impossible. Thus the reduction of $g$ is coprime to the first product and its square must divide $P_h$ modulo $p$. It is still monic. With no linear root, it has degree at least two. This requires $h\ge4$. See [OnePrime](OnePrime.lean) and [NearPrime](NearPrime.lean).

All offsets through three with $h<p$ are therefore covered. For $p=3,h=3$ the same allowance is $5+1$. In particular the zero reading settles at **$p+1$ and $p+3$ for every odd prime**. For larger offsets the smaller resultant being nonzero modulo $p$ also suffices. [Transfer](Transfer.lean) gives this test and its consequence for all sufficiently large prime shifts of an already certified offset.

## 7. A terminating decision at a fixed integer target

For fixed $k>0,y\ge0$, [Search](Search.lean) checks two kinds of data during round $i$.

- A positive result is a successful tree at precision $i+1$.
- A negative witness gives polynomials $g,u$ with integer coefficients and $F=g^2 u$, plus natural numbers $n,e$ with $v_2(g'(n))=e$ and $2^{2e+1}\mid g(n)$.

The latter inequality is the strict Hensel condition. It gives a 2-adic root of $g$ and hence a repeated root of $F$. Conversely a repeated 2-adic root is integral. Its minimal polynomial divides $F$ twice and has nonvanishing derivative at that root. Nearby natural numbers satisfy the strict inequality, so a finite negative witness exists. [Countercheck](Countercheck.lean) proves both directions.

[Witness](Witness.lean) stores coefficients in lists. Horner steps evaluate the polynomial and derivative together. Equality of the proposed product with the cleared level is checked at more distinct integer inputs than the degree bound. The code enumerates one possible witness per round by a natural-number encoding. A finite positive or negative certificate must eventually appear. The termination proof is erased from the executable. It gives no practical worst-case runtime.

The [faster implementation](ShortCircuit.lean) skips the second child as soon as the first is unresolved. Lean proves identical results, including unresolved intermediate rounds. No negative witness is claimed for a particular natural reading in this study. The separate test of the polynomial $X^2-17$ at 1 exercises only the lifting inequality.

## 8. An application to actual hits at eighteen

A binary ending of length $d$ inside one period contributes $2^{m+b-d}$ distinct futures. If all matching positions count at most $c$ then $d\ge m+b-\lfloor\log_2 c\rfloor$, using natural subtraction. The earlier interpolation result bounds the number of disjoint minimal endings by $k$. Within any interval of length $2^{m+b-\lfloor\log_2 c\rfloor}$ each contributes at most one row.

To use this for a hit search starting at $u$, let $b=\lceil\log_2 S_k(u)\rceil$. Every hit at or above $u$ has a count divisible by $2^b$ by monotonicity. The preceding argument therefore bounds actual hits, using just the zero-reading family. [BandsAgain](BandsAgain.lean) also allows lower justified precisions.

At $k=18$, every zero reading from ten bits onward has 168 futures. We get at most eighteen hits in an interval starting at $u$ of length $2^{b-3}$ when $b\ge10$. This length is at least $S_{18}(u)/8$. [Eighteen](Eighteen.lean) checks the interval below $2^{1024}$ exactly. Its only hit is 37. At $u=2^{1024}$ we have $b=18380$, yielding the next interval of length $2^{18377}$. The bound on the number of hits there is not an assertion that any of them exist.
