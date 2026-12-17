# The hidden prime

[Open the five experiments](index.html) · [Proof map and replay](MAP.md) · [Nine reader questions](chapter.json) · [Where else did 17 turn up?](SEVENTEEN.md)

Suppose a point pulses. What would let you tell that a pulse happened?

Even with a record from before and after, the answer depends on what the instrument can distinguish. Try **Hidden prime**. Stop at the square. Turn the dial all the way up. Then advance one integer and compare 14 decimal places with 15.

| Try | Change one thing | What can go wrong? |
| --- | --- | --- |
| [Hidden prime](index.html#prime) | Give the instrument one more digit | A unique exact answer may be fragile. |
| [Two arrows](index.html#arrows) | Keep the pair together | A test of every single mixture can miss their joint cost. |
| [Cancellation](index.html#sum) | Restore a sign | Term sizes may hide a zero. |
| [Two clocks](index.html#clocks) | Reverse the order of two limits | Every fixed case can eventually work without a common deadline. |
| [Two totals](index.html#totals) | Replace two equalities by ceilings | The same subtraction can lose its justification. |

## The general question

Let $x$ be a possible state, $g(x)$ the answer you want, and $E(x,y)$ the statement that the instrument could report $y$ in state $x$. Keep **all** the answers that could have produced the report.

$$A(y)=\{g(x):E(x,y)\}.$$

* **Empty.** The instrument model cannot produce this report.
* **One answer.** The report settles the question, even when several states fit.
* **Several answers.** The question remains open. The set records exactly what is still possible.

[Precision.lean](../../CleanPeaches/Translation/Precision.lean) extends the [receipt theorem](../../CleanPeaches/Translation/Receipts.lean) to a relation. The state space and the readings may both be infinite. When the answers are finite and the sender sees $y$, the least extra fixed-width cost at a reachable report is $\lceil\log_2 |A(y)|\rceil$ bits. A budget that works everywhere must cover every report. A zero-bit result alone cannot distinguish an unreachable input from a settled question.

**Why APCI fits.** Treat a state together with an allowed report as one event. The trace keeps the report. A decoder exists on reachable reports exactly when equal traces always give equal answers. The [optional client](BridgeAPCI.lean) applies the original [APCI interface](https://github.com/Grativy6/PAL-Lean-Audit/blob/5d5f88d283cd3fdab27aa2c7d91ceb0745653cd0/projects/APCI/APCILeanAudit/Interface.lean) directly. No subsequent calculation of the report alone can undo a collision. See also [the prime-handle bridge](../prime-handle/README.md#the-positive-half-of-apci).

### When is the error small enough?

Take an instrument that can report any real $y$ with $|f(x)-y|\le\varepsilon$, where $\varepsilon\ge 0$. It can always answer correctly exactly when

$$g(x)\ne g(x')\quad\Longrightarrow\quad |f(x)-f(x')|>2\varepsilon.$$

At equality, the midpoint is a possible report for both states. Allowing one shared endpoint matters. For **one particular report**, check the answers at that report. In the drawer below the prime instrument, a report of 17.002 still settles the yes/no question for error 0.0005, although the midpoint 17.0025 can already hide a disagreement. Decimal rounding uses fixed bins and has its own boundary convention.

### Who knows the report?

Imagine three doors and a prize behind one. The report tells you which **one** door has been ruled out. There are always two choices left. With the report in hand, the sender can identify the prize with one bit.

Write the tag on each door before anyone knows which door will be ruled out. With just two tags, some pair must share one. Ruling out the third door exposes the collision. Two bits suffice. [Proof](Timing.lean) · [Another triangle](../two-primes/THIRD.md)

## The hidden prime

For a positive multiple $q$ of 18,480, take an auxiliary prime $d\equiv q/2-1\bmod q$. Keep $q$ and the cutoff $N$ fixed when comparing candidates. The receiver sees the difference $G_d(N)=R_{d,q}(1)-R_{d,q}(N)$ of two [centered prime sums](../../New/Reduction/Zeros/PrimeError.lean). The unknown additive constant cancels. The observer is not given $d$ or a promise that the cutoff was selected from its square.

At $d^2$ something unusual happens. This is the first measured power of $d$. Its coefficient is $\log d$, but its contribution to the smoothed sum is still zero. One integer later its contribution is

$$\frac{\log d}{d^2(d^2+1)}.$$

For $d=9239$, $q=18480$, here is a pair of legal histories.

| Cutoff | Decimals | 9,239 | Another prime |
| ---: | ---: | --- | --- |
| 85,359,121 | 15 | 0.003711820188700 | 0.003711820188700 |
| 85,359,122 | 14 | 0.00371182018878 | 0.00371182018878 |
| 85,359,122 | 15 | 0.003711820188780 | 0.003711820188781 |

[Lean](prime/At9239.lean) proves that another prime with the required history exists and determines the exact difference. We leave its identity unspecified. [Integer bounds](meter.py) on 626 preceding nonzero contributions certify the decimal cells. The dial uses those bounds. Fifteen decimal places distinguish this particular pair.

**Where 17 bits enter.** Ask which of 17 future primes have positive weight. At the square, all 131,072 answer patterns can still occur. One integer later, the exact base reading has one answer. A single nearby reading at that very same cutoff admits all 131,072 patterns again. We can make that distance arbitrarily small, while preserving the required box of twists. All 17 questions stay fixed within each comparison.

[The new theorem](prime/Resolution.lean) proves both sides. At any fixed integer cutoff above 1 the exact readings form a finite set. For each report some positive tolerance preserves its answers. Yet for **any** proposed positive tolerance there is an example where an exact report costing zero extra bits costs exactly 17 under that error allowance. The statement works for any number of questions. [How the square and the box work](PRIME.md)

## Two arrows

In units of 1/36 the columns are $(9,0)$ and $(0,9)$. Add a third of the first to the second. Now the second is $(3,9)$. A third direction of integral length 16 stays fixed. For any integers $u,v$, one mixture $(uA+vB')/3$ has coordinates $(3u+v,3v)/36$. Multiplication by 36 clears both. The 432 cases on the page cover all residue choices for this test.

Keeping **both** arrows requires independent step counts divisible by four and twelve. That costs index 48, beyond a budget of 42. A whole-step change restores the index of 16. The volume never changes. [Room A’s grid proof](FortyTwo.lean)

## Cancellation

Room B’s [translated data](Cancellation.lean) use the [retained chain of lifts](../../New/UpperBound/Objects/Columns.lean). For every starting translation supported above the level, a different first entry can give identical translated data. Give the labels coefficients $+1$ and $-1$. The resulting weak datum satisfies the support, size and invariance conditions and the entire restricted chain is zero.

The [scalar example](Signs.lean) shows why even arbitrarily large individual magnitudes can miss this. It also proves the complementary rule for equal inner terms with the same sign. Keep one representative and its multiplicity, then keep the outer signs. The public arithmetic client proves cancellation for a given supported input. It makes no size claim about that individual input.

## Two clocks

The small grid reads 1 if time is at most the stage number. Hold a row fixed and move right. Eventually it reads zero. Hold a column fixed and move down. Eventually it reads one.

In [the arithmetic version](prime/Limits.lean), hold the prime fixed and the difference $R(e^v)-R(e^{v+1})$ tends to zero as $v$ grows. Hold $v$ fixed and take later primes in the constructed sequence. It eventually equals $1/\varphi(q)$, or $1/3840$ for $q=18480$. A [prescribed diagonal](prime/Diagonal27.lean) can keep that value at every step. The proof uses the fixed-prime order. The reverse-order failure concerns a stronger claim.

## Two totals

If $4g+c=42$ and $3g+c=25$, subtraction gives $g=17$. With upper bounds instead, every $g$ works. Choose $c=\min(42-4g,25-3g)$. That last counterexample is about the scalar inference.

[Two real records](ledger/Read29.lean) have totals $T_j=a(jG+hC)$ and $T_{j-1}=a((j-1)G+hC)$. Their difference divided by $a$ recovers $G$, which identifies the hidden prime at these cutoffs. The [construction](ledger/Pack29.lean) leaves enough slack to change one selected place and keep the same level and norm witnesses. The exact identity and the separate estimate play different roles.

[Proofs and reproduction](MAP.md) · [Workshop](../../WORKSHOP.md) · [Gallery](../index.html)
