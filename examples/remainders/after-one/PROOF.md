# A shared number for the survivor lists

[Example](README.md) · [Try 20](index.html) · [Cost of the extra information](PRICE.md)

15 December 2026 · Room A for Chris Pang. One fixed observation, a known finite roster of names, one natural value $x_i$ per name. Names may be distinct even when values agree.

## What the original theorem supplies

The public [record definition](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/CleanPeaches/Translation/Residue.lean#L10-L35) uses an empty state or a class with a base and period. The key [agreement lemma](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/CleanPeaches/Translation/Residue.lean#L63-L79) states that a nonempty class forces remainder $r$ at $m$ exactly when all its input values have that remainder. [All moduli](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/CleanPeaches/Translation/Residue.lean#L127-L133) determine the class. We import that definition. At period zero, two numbers are congruent precisely when equal. Actual queries still use positive moduli.

## What one withdrawal can change

Write $g$ for the baseline period and $g_i$ for the period after removing name $i$. Each $g_i$ is a multiple of $g$. When at least three names are present, take two different removals $i,j$. There is a name left in both lists. A common divisor of $g_i$ and $g_j$ makes every value in either list agree with the value of that common name. Their union is the whole roster. Consequently

$$
\gcd(g_i,g_j)=g.
$$

This proves two useful facts.

1. For positive $g$, the factors $r_i=g_i/g$ are pairwise coprime. Any given prime can increase its exponent at only one removal.
2. A supplied $x_i$ works as the common number if and only if $g_i=g$. It is present in all the other lists. If it also agrees with its own survivor list modulo $g_i$, then every initial value agrees at $g_i$, forcing $g_i\mid g$. The converse follows immediately.

[Common.lean](Common.lean) · `divides`, `meet` and `from_member`. [Anchor.lean](Anchor.lean) · `factors` and `original`.

## Two values are enough to compute it once the periods are known

Choose any two distinct names $u,w$, ordered so that $x_u \le x_w$. If $g=0$, every original value is equal. Otherwise choose $t$ by the Chinese remainder theorem and form $z$ as follows.

$$
t\equiv1\pmod{r_u},\qquad t\equiv0\pmod{r_w},\qquad
z=x_u+t(x_w-x_u).
$$

After removing $u$, the difference $z-x_w=(t-1)(x_w-x_u)$ is divisible by $g_u$. After removing $w$, the difference $z-x_u$ is divisible by $g_w$. For every other removal both chosen names survive, so the same linear combination agrees with them at that period. This construction works also when a factor is zero, in which case its condition specifies $t$ exactly.

For 0, 2 and 5 take the first two names. We need $t=1$ modulo 3 and $t=0$ modulo 5. Taking $t=10$ gives $z=0+10(2-0)=20$. This calculation uses only two values **after** the periods are available. Computing those periods may require every row. [Anchor.lean](Anchor.lean) · `construct`, `exists_base` and `recovers`.

## A family of possible removals

Give each survivor list $S$ its actual period $g_S$. Seek one $z$ such that its residue modulo $g_S$ supplies the base in every case. For every assignment of values to the names this is possible if and only if every pair of lists intersects, including a list paired with itself.

**Why sufficient.** Suppose a number already works for several lists and let $H$ be the least common multiple of their periods. Add one list with period $m$ and choose a member $a$ in the new list. For each prime power dividing both $H$ and $m$, some previous period contains that prime power. A name shared by the corresponding two lists shows that the previous number agrees with $x_a$ modulo the power. Thus they agree modulo $\gcd(H,m)$. The generalized Chinese remainder theorem produces a new number preserving the previous congruences and taking the new one. The [Lean proof](Overlap.lean) includes zero periods and the empty family.

**Why necessary for a universal guarantee.** An empty survivor list cannot be a nonempty arithmetic class. For two disjoint lists, put 0 on the first and 1 on the second. They demand incompatible answers even for parity. Particular values on disjoint lists can still happen to agree.

For up to $k$ withdrawals from $n$ names, two survivor sets of size at least $n-k$ always meet if $n>2k$. Otherwise one can choose complementary survivor sets of permitted sizes. [Overlap.lean](Overlap.lean) · `shared_iff` and `majority`.

## What to replay

[Examples.lean](Examples.lean) checks the small lists against the published arithmetic definition. It also shows why dropping a second name can exceed an earlier summary. The triples 0, 2, 5 and 30, 32, 35 agree before and after every single withdrawal, yet dropping the first two names gives 5 versus 35. [Copies.lean](Copies.lean) checks the linked-copy case.

Run `python3 -B check.py 0 2 5 --modulus 3` or `python3 -B check.py 5 5 8 --modulus 5` using Python 3.10+. The [script](check.py) computes all withdrawal periods with a forward and reverse pass and decodes them from the shared number. Its small optional subset search keeps a single list of original names throughout all removals. Slot numbers start at zero. A null label count denotes an unbounded alphabet.

For Lean, run `python3 -B replay.py "$LEAN_PEACHES"` in the prepared environment. Supply a Lean PEACHES Git repository containing commit `cb08fefaf062a10759ee1b7e7bbab92175e730f8`, Lean 4.37.0-rc1 and compiled Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` on `LEAN_PATH`. [The runner](replay.py) checks nine Room A source digests, reads the published record locally and builds and replays ten modules with Leanchecker. The 35 named Room A axiom reports use only the standard set. [The extra count for unknown periods](PRICE.md#when-the-named-periods-must-travel-too) has a separate written proof and executable tests.
