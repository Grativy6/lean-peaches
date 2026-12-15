# What the remainder decisions determine

[Try six positions](index.html) · [Examples](README.md) · [Offline test](check.py) · [Proof replay](../replay.py)

15 December 2026 · Room A. Fix one observation. A list gives all its possible natural-number inputs, with zero allowed. For a specified family of old moduli, record emptiness and, for each modulus, whether there is a single remainder and what it is. The new question assigns a value $f(x)$ to each number. A rule is safe when identical old records always give identical new decisions. This is a statement about observations. It does not grant access to the underlying values.

## The two-list test

Let $u,v$ have the same new answer. Try adjoining $z$. It passes the old checks if every old modulus that puts $u,v$ together puts $z$ in that same class. The following condition is necessary and sufficient for safety on **all** finite lists of naturals.

> Whenever $z$ passes those checks, $f(z)=f(u)$.

Necessity compares the pair and the triple. To see sufficiency, take any one answer class with at least two inputs. Pick a pair $u,u+d$ in that class with the smallest positive gap. Every natural number congruent to $u$ modulo $d$ passes the pair’s tests. The condition puts them all in the class. There is no room for another residue. In the block from $kd$ through $kd+d-1$, any other number would be less than $d$ from the representative $kd+(u\bmod d)$.

Consequently an old modulus agreeing on this closest pair agrees on the whole answer class. If one input list forces this class, any other list with the same old decisions must also satisfy every check of the pair. So it forces the same answer. A class containing only $u$ uses the repeated pair $u,u$. Run the argument in both directions. Existence agrees by hypothesis.

[Pair.lean](Pair.lean) · `progression` and `pair_iff`. The pair can be chosen anywhere in the input domain. It need not be a pair taken from an already supplied failure. Numerical values are unbounded.

## The prime cutoff

Give the new rule an alphabet of at most $q$ values. Suppose every prime verdict is available and $f$ is safe. Let $P$ be the product of all primes up to $q$.

1. Inspect $x, x+P,\ldots,x+qP$. Two have the same new value. Their difference is $jP$ with $1\le j\le q$. Its prime divisors are exactly the primes through $q$.
2. The two-list test now forces $f(x)$ and $f(x+P)$ to equal that common value. In fact every input agreeing with $x$ at the small primes gets that answer.
3. For an answer class, use its representatives from one period and add $x,x+P$ from that class. A prime fixed throughout this list divides $P$. If an outsider agrees at all those fixed primes, adding it changes no old verdict, a contradiction. Thus each answer class is specified by its constant small-prime remainders.
4. Conversely, if every outsider is excluded by such a fixed prime, a receiver can check the fixed residues of each answer class. A matching class is forced. If none match on a nonempty list, its answer is open.

For sharpness, if $q$ is itself prime, take the new rule $x\bmod q$. Zero and the product of all primes below $q$ agree at every smaller prime but differ at $q$.

[Cutoff.lean](Cutoff.lean) · `collision` and `forced_period`. [Answers.lean](Answers.lean) · `classify`, `small_iff` and `attained`. [Table.lean](Table.lean) · `two_answers` and `per_prime`. For a new numeric function followed by a remainder at a chosen prime $p$, apply the cutoff to that remainder with $q=p$.

### If the period is known already

Let $L>0$ be a promised period of $f$. Only a prime dividing $L$ can be fixed on any answer class, since $x$ and $x+L$ have the same label. Check the class within one block using just the primes that divide $L$ and are at most $q$. Those remainders also repeat across the boundary. [Block.lean](Block.lean) proves `period_test`. A guess at the period based on a prefix cannot supply the promise.

[The executable checker](check.py) uses a second constructive method to hand back a small failure. For each label find its shortest circular gap $d$ in one block, including the wrap to its first occurrence in the next block. Pick that pair $u,u+d$. Let $r$ be the product of the distinct prime factors of $d$, with $r=1$ for $d=1$. Try the addresses $u+r,u+2r,\ldots$ through $u+L$.

A different label gives an actual failure for the pair and one more input. Otherwise $r=d$, since a smaller step back to the same label contradicts the shortest gap. Also $d$ divides $L$. A nonzero last fragment before $u+L$ would be an even shorter gap. All the points at spacing $d$ have that label and no extra occurrence can lie between them. That label is recognized precisely by its saved prime residues. Two copies of a known period are enough for this search. They are not a way to infer the period of an arbitrary program.

## Sparse inputs

Start from a finite set of primes including 2 and 3. Write $M$ for their product and make one number $M/p$ for each prime $p$. Admit only these numbers and 1. Ask whether a number equals 1.

No prime is constant on the initial list. If a prime divides the difference of the two entries $M/2$ and $M/3$, it divides $M/6$. It must be one of the chosen primes. Its own row is nonzero modulo that prime, while every other row gives zero. So adding 1 changes no old answer. But omit any row $M/p$ before adding 1 and the remaining nonempty list forces zero modulo $p$. That prime detects the addition. Empty input is distinguished separately.

[Sparse.lean](Sparse.lean) uses the published [prime-product rows](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/examples/remainders/NextPower.lean) at exponent zero. `no_bound` gives arbitrarily many required distinct entries to hide the addition of 1. The earlier source studied changes of exponent. Here the old family stays fixed and the new question is Boolean.

## Changing the record

[The published theorem](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/examples/remainders/Transfer.lean) supplies the classification for a full record. [Crossing.lean](Crossing.lean) proves `both`. An affine rule modulo a prime is either constant or a permutation of input residues. For a four-periodic rule, compare $n,n+4$ with $n,n+4,n+2$. Every prime verdict agrees. The first two outputs coincide, so the third must also coincide if all output prime verdicts are to agree. This forces period two. Conversely a parity-only rule can be answered from the original parity decision alone, for **every** new modulus.

[Upgrade.lean](Upgrade.lean) rules out even a nonconstant affine transformation for the prime-input, all-moduli guarantee. Write the slope $a>0$. Inputs 0 and 4 have the same old prime verdicts with or without 2. Their transformed numbers agree modulo $4a$, while the extra number differs by $2a$. `upgraded_iff` proves the exact boundary. `wave_cross` and `other_cross` give the two strict examples from [the pencil test](README.md#two-promises-that-cross).

## Replay

Run `python3 -B check.py 012310 --census` or `python3 -B check.py 012312 --values 1 4 7` with Python 3.10+. The word supplies the full period, one character per label. The check at the end over a limited first block is offered for lengths up to ten. All 4,096 six-position rules and 9,840 ternary words of lengths one through eight were independently compared with the answer-class criterion. The finite tests check code. The general statements use the proofs above.

For the [reader trial](with_clean.py), set `CLEAN_PEACHES` to the checkout at `c3cffce9176ac8a3f4af40c259ed3020cdf3595f`. Run `PYTHONPATH="$CLEAN_PEACHES" python3 -B with_clean.py`. It exercises the [full arithmetic record](https://github.com/Grativy6/clean-peaches/blob/c3cffce9176ac8a3f4af40c259ed3020cdf3595f/residues.py). The prime-only comparison is local. The three-step rule is calculated on original rows, outside the published transform interface.

From the root, use the [Mathlib setup](../../../openai-math/README.md#replay-with-mathlib) and run `python3 -B examples/remainders/replay.py`. The [chapter runner](../replay.py) includes all eight of these modules. The [audit](../Audit.lean) checks 24 named results from this study alongside the original-row proofs.
