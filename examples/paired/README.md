# Where did Five go?

[The seven histories](index.html) · [Which side tells you?](sides.html) · [Questions](chapter.json) · [Gallery](../index.html)

Look at $6/1$ and $30/5$. Both leave six. Only one had a Five in it. If someone hands you the reduced fraction, how much extra information do you need to answer their next question?

## A mark that disappears

Use one prime per name in a shared registry. A blue mark multiplies the top by that prime. A green mark multiplies the bottom. Both start at 1. Only positive integer products are in scope. Assume complete inputs under the declared rule. A missing batch could change the answer.

In [the first experiment](index.html), select **Five, blue then green**.

- **Six only.** “Did Five occur?” stays open. The two paths above witness the loss.
- **+ Names.** The only missing name is 5. We can now answer every question about which primes appeared. There may have been more than one Five.
- **+ Factor.** The greatest common divisor is 5. Multiplying both reduced numbers by 5 restores 30 and 5. Choose **Same record, different story**. The last color changes.

The [seven-row board](questions.json) uses [ordered tails](trails.json) following a blue 2 and a blue 3. Each row has one reduced reading. The minimum fixed length of an answer label is 0 bits for the net, 1 for the presence of Five, 2 for all names, 3 for the canceled factor, 3 for the original products and 2 for the last color of Five or its absence. Those are six different questions. The price excludes the shared decoder, source material and computation.

## What needs to travel?

For original products $B,G$ write $c=\gcd(B,G)$, $u=B/c$, $v=G/c$. Then $(u,v)$ is reduced. Suppose the receiver has $(u,v)$.

| Question | What else suffices | Example of information that can still be lost |
|---|---|---|
| What is the net after multiplying two ratios? | Nothing beyond both reduced pairs | A factor can cancel across the two inputs |
| Which prime names have appeared? | The set of prime divisors of $c$ absent from $uv$ | 12/2 and 6/1 both name just 2 and 3 |
| How many marks of each kind were there for every name? | $c$ restores both products, then use prime factorization | The order of the marks |
| Which occurrence came last? | A last-event observation for the chosen name | Earlier events and their sources |

Why is the names answer exact? Every prime in $BG$ divides $uv$ or $c$. Those in $uv$ are already visible. At a fixed reduced reading, two original accounts give identical presence answers exactly when their sets of missing names agree. A receipt that answers every presence question must therefore distinguish those sets. This is recoverability, independent of a particular serialization.

Let there be $m$ fresh prime labels absent from both products. For any subset, multiply both sides by the product of the selected labels. The reduced pair stays fixed. Distinct subsets have different presence answers. Thus the worst case takes **exactly $m$ bits** when those labels can vary freely. The upper code is a presence bit per label. Correlated inputs can be cheaper.

### A merge can hide a new name

One desk retains $2/1$. Another retains $1/2$. Neither desk has an erased name. Combining both desks gives $1/1$, with 2 erased. Recover each set of used names, take their union, then remove the names visible in the new net. Simply combining the two erased-name lists would lose 2.

If both desks retained counts, the new canceled factor is

$$c_1 c_2 \gcd(u_1u_2,v_1v_2).$$

The last term is the cancellation created by the merge itself. Copies do not introduce a new name. Multiple uses of the same source are not independent observations.

## One side or both

[Try 4, 5 and 6](sides.html) on the reduced fraction 2/3. The original products were $2c$ and $3c$. You want to know if $m$ divides the erased factor $c$. You can ask whether it divides the original top or the original bottom. The side must be chosen from the reduced fraction and the modulus before seeing the answer.

| Test | Can the top alone answer for every $c$? | Can the bottom? | Interior of the corresponding Pascal row | Interior gcd |
|---|---|---|---|---:|
| 4 | No | Yes | 4, 6, 4 | 2 |
| 5 | Yes | Yes | 5, 10, 10, 5 | 5 |
| 6 | No | No | 6, 15, 20, 15, 6 | 1 |

**Single-side criterion.** A side whose reduced value is $u$ always works exactly when $\gcd(m,u)=1$. Coprimality lets us cancel $u$ in the divisibility question. Otherwise take a common prime $p$. Both $c=m/p$ and $c=m$ make $m$ divide $uc$. Only the latter makes $m$ divide $c$. Even an arbitrary decoder of that one bit cannot distinguish them.

For $m\ge2$ this gives three regimes.

1. **Prime.** Every side that is not already a multiple works. Conversely a composite has a proper nonunit divisor that is unsafe.
2. **Power of one prime.** There is always at least one safe side. The two reduced numbers cannot both contain the underlying prime. For a higher power, mere failure to contain the whole power is insufficient.
3. **At least two distinct prime factors.** Put two different prime divisors on opposite sides. The resulting fraction is reduced, yet neither side is safe by itself. The two bits together always work, since $\gcd(uc,vc)=c$. Particular fractions may still have a safe side.

### The Pascal connection

Let $D_m$ be the gcd of $\binom{m}{j}$ for $1\le j<m$. Mathlib proves that a prime power gives its underlying prime and any other $m>1$ gives 1. See [Gareth Ma’s Lucas file](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Nat/Choose/Lucas.lean#L201-L226) at the replay pin.

The [bridge](Pascal.lean) proves the following consequences for $m\ge2$.

- $D_m=m$ exactly when **any nonmultiple** works.
- $D_m>1$ exactly when **some side works on every reduced fraction**.

The triangle is a second way to recognize the same two classes. The direct test on a given fraction needs just a gcd. The number 1 is excluded because divisibility by 1 is automatic.

## Which copy follows an edit?

The initiating question came from a three-color drawing. One workshop room asked what the lost factors tell us. Another asked what changes when the source changes. Room B’s binomial work suggested comparing the side criterion with Pascal’s triangle.

Consider $6T/B$. Each occurrence starts at 5. It can be live (L), copied and saved from the source (S), or an independent constant (I). A live slot reads the current positive rational $x$. A saved or independent slot stays at 5.

| Top, bottom | Value at 5 | Value at 7 | Exact procedure can read both slots offline |
|---|---:|---:|---|
| LL | 6 | 6 | No |
| LS | 6 | 42/5 | No |
| SL | 6 | 30/7 | No |
| SS | 6 | 6 | Yes |
| II | 6 | 6 | Yes |

On all nine placements the numerical function is one of $6$, $6x/5$ and $30/x$. At any positive $x\ne5$ those values are distinct. Even complete knowledge of that function and both ancestry flags leaves LL and SS together. Offline replay separates them. This is a question about executing the original procedure, which reads both slots. An alternative formula can return 6 without either read.

Independence, authority and consequences ask different questions. In a fictional permissions log, an active entry followed by withdrawal and the reverse history could yield equal counts. The last entry differs. A system acting on that information needs the current scoped source and its authority. The cancellation example does not decide permission.

## Check this chapter

| File | Scope |
|---|---|
| [Trace.lean](Trace.lean) | Recoverability, exact fresh-label price, merge, repeated names and order loss |
| [Follow.lean](Follow.lean) | Positive edits, offline ambiguity, resolving the two-slot board and its five label counts |
| [Sides.lean](Sides.lean) | The single-side test, arbitrary one-bit decoder, prime and prime-power characterizations |
| [Pascal.lean](Pascal.lean) | Reduction of both universal tests to Mathlib’s binomial gcd statements |

From the repository root, the first command needs Python 3.10 or newer. The optional second pass checks every answer against the Rust reader. The final command uses the same [Mathlib-only installation](../../openai-math/README.md#replay-with-mathlib) as the spectral chapter. All intermediate Lean objects are temporary.

~~~sh
python3 -B examples/paired/check.py
cargo build --locked --manifest-path reader/Cargo.toml
python3 -B examples/paired/check.py --reader reader/target/debug/clean-peaches-reader
python3 -B examples/paired/replay.py
~~~

The finite controls compare 6,561 product pairs, 65,536 merges, all single-side residues for moduli 2 through 137, and the nine placements at selected edits. The general claims come from the Lean statements.

To read an individual question or export a selection, use [chapter.json](chapter.json) as the optional index. The resulting lookup carries its question, assumptions, source and limits. Opening it does not run a proof.

~~~sh
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/paired/chapter.json --brief pairs.side
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/paired/chapter.json --shelf pairs.five pairs.names pairs.counts pairs.last pairs.side pairs.four pairs.feed > paired.json
~~~

## Open

When the same source is copied into more than two positions, which edits can distinguish where it will be read again? What does the receiver need if it also matters which copy was used first?
