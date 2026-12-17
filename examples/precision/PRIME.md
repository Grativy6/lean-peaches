# A square, an integer and two orders of observation

[Back to the experiment](README.md#the-hidden-prime) · [Proof map](MAP.md)

## A hidden prime with a prescribed history

Keep a positive modulus $q$ divisible by 18,480. Take a prime $d$ congruent to $q/2-1$ modulo $q$. Write

$$w_d(n)={\bf1}_{n\equiv1\bmod q}\Lambda(n)\big(1-(n/d)\big),
\qquad F_d(x)=\sum_{1\le n\le x} w_d(n)(1/n-1/x).$$

Here $\Lambda$ is the von Mangoldt function and $(n/d)$ the Legendre symbol. The [centered remainder](../../New/Reduction/Zeros/PrimeError.lean) subtracts $\log x/\varphi(q)$ and a constant depending on $d,q$. Subtracting two centered readings at the same $d,q$ cancels this constant.

Fix $\beta>1/2$ and a height $H$. Our admissible candidates also have to clear a box. Every character of the original modulus twisted by the candidate’s quadratic character must have nonvanishing entire function for $\Re s\ge\beta$, $|\Im s|\le H$. Why should the reader still face any ambiguity?

The [density estimate](../../Lib/Analytic/QuadraticTwist.lean) bounds the number of bad primes up to $X$ by $O(X^{1-\delta})$ for $\delta=(\beta-1/2)/9$. Tau Ceti’s progression theorem gives infinitely many primes outside that exceptional set in **any fixed reduced progression**. We can refine the progression in which we search without changing the character group on which we count the bad primes. [Selector](prime/Selector.lean)

Take $M$ to be $q$ times the product of the positive integers below $d^2$ coprime to $d$. Choose a larger prime $r$ congruent to $d$ modulo $M$ that clears the box. Below $d^2$, the only prime power divisible by $d$ is $d$ itself, outside the measured class. Every remaining candidate in the class is 1 modulo 4. Quadratic reciprocity makes $(n/r)=(r/n)=(d/n)=(n/d)$ there. The earlier weights agree. [Clone](prime/Clone.lean)

To prescribe the next bit at a prime $p\equiv1\bmod q$, start with an auxiliary prime larger than $p$. Preserve its residue modulo $(p-1)!$. Choose a nonzero square or nonsquare residue modulo $p$. The Chinese remainder theorem combines the two choices and Dirichlet’s theorem gives another prime in the combined class. This keeps all earlier weights and sets the new weight to zero or $2\log p$. Do this in increasing order on a finite list. Apply the box selection once more beyond that list. **One final prime realizes the whole word.** [One step](prime/Next24.lean) · [Induction](prime/Patterns.lean) · [Box and answer count](prime/Answers27.lean)

## The first unavoidable mark

The class of $d$ has order two. The measured powers of $d$ therefore have even exponents. At $d^2$ the base prime contributes weight $\log d$, while every different auxiliary prime gives weight zero there. The smoothing factor $1/d^2-1/x$ is still zero at $x=d^2$. At the next integer the contribution becomes $\log d/(d^2(d^2+1))$.

Could all the other terms compensate for this mark? For integer cutoffs $0<X<N$ define $c_r(n)$ to be $1-(n/r)$ on measured prime powers and zero elsewhere. Write $p(n)$ for the smallest prime factor, with $p(1)=1$. Let $j=\max(n,X)$ in each factor and form

$$C_r=\prod_{n=1}^{N}p(n)^{c_r(n)(N-j)N!/j}.$$

All exponents are nonnegative integers. The two cases $n\le X$ and $n>X$ give

$$\log C_r=N\cdot N!\,(F_r(N)-F_r(X)).$$

For $N>d^2$, $d$ divides $C_d$ and divides no $C_r$ for a different auxiliary prime $r$. Equality of the exact increments would force equality of the integers. This gives an identification theorem without asking anyone to construct that enormous product. [Square](prime/Square.lean) · [Integer](prime/Integer.lean) · [Threshold](prime/Threshold27.lean)

## Why the order of choice matters

At fixed $N$, the finitely many natural digits $c_r(n)\in\{0,1,2\}$ give only finitely many readings. Remove a given report from that finite set. The remaining set is closed and misses that report. Some positive error radius still excludes it. [Local stability](prime/Resolution.lean)

Now fix the allowable error **before** choosing the instance. For arbitrarily large $d$, one attainable reading at $N=d^2+1$ admits a single answer word. Just $\log d/(d^2(d^2+1))<1/d^3$ away, another attainable reading admits all $2^k$ words for the very same questions. A closed error interval around the first report can therefore include every word. This is a local price at a specific report. A code required to work at every report must also pay for the second reading, even at exact precision. [Nearby worlds](prime/Noise27.lean) · [The 17-question case](prime/Check27.lean) · [Receipt price](prime/Resolution.lean)

## Two clocks on one sequence

The prime number theorem input applies after the prime is fixed. For that prime, $R_{d,q}(e^v)-R_{d,q}(e^{v+1})$ tends to zero as $v$ increases.

For the opposite order, an arbitrarily long silent prefix is possible. Multiply $q$ by the product $W$ of the odd positive integers up to the desired horizon. A prime in the class $qW/2-1$ modulo $qW$ stays in the required class modulo $q$ and is $-1$ modulo every relevant odd integer. Reciprocity makes the weights vanish through that horizon. Impose the box after preserving those weights.

Choose increasing primes with growing silent prefixes, and boxes of height $n$ starting at $\beta_n=1/2+1/(n+1)$. For each fixed $v$, both endpoints eventually lie in the silent prefix. The difference is then exactly $1/\varphi(q)$. Even the times at which this occurs can be prescribed in advance, by requiring a sufficiently long prefix at each stage. [Silence](prime/Quiet.lean) · [Schedule](prime/Schedule27.lean) · [Limits](prime/Limits.lean) · [Diagonal](prime/Diagonal27.lean)

This rules out a common deadline for the absolute error test. The original [one-sided argument](../../New/Reduction/OneSidedBound.lean) keeps the prime fixed before taking a sufficiently late cutoff.

## What two totals keep

In [the exact source identity](../../New/Reduction/PrimeSums.lean), $h$ counts the places of class 1 and $j$ the selected places of class −1. The two cutoffs are $x,y$ and $a=xb$. Write $G=R_{d,q}(x)-R_{d,q}(y)$ and $C=R_{d,1}(y)$. Then

$$T_j=a(jG+hC),\qquad G=(T_j-T_{j-1})/a.$$

Both totals can actually be produced at the same level. Use two fixed exponents $0<\eta<\varepsilon<1/100$. Obtain a denser sparse set at the smaller exponent. For all sufficiently large $x$, this gives $h\le jx^\eta$ and $2h\le j\log b$ at the larger cutoff. Since $\log b\le h$, removing one selected place still leaves enough. Subsets inherit sparsity.

Changing its weight lowers the start of the permitted level window by at most one. The original existence proof has a prime in a window of width $W=x^{\varepsilon/6}$. Since $W+1\le\sqrt{\log b}$ at these scales, the very same prime fits after the change. Both records retain the same arithmetic witnesses. The prime square lies below the first cutoff, so the preceding integer argument applies. [Construction](ledger/Pack29.lean) · [Erase one](ledger/Erase29.lean) · [Joint supply](ledger/Supply29.lean) · [Recover the prime](ledger/Read29.lean)

The order of the totals and their common scale matter. The [upper-bound test](ledger/Upper29.lean) is a scalar counterexample to subtracting ceilings. It makes no assertion that arbitrary scalar choices arise as arithmetic records.
