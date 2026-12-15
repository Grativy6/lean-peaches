# What gives away Seventeen?

[Open the experiment](index.html) · [Keep a route open](CARRY.md) · [When can you name both visits?](CHANGE.md) · [What does asking reveal?](RETURN.md) · [Proof map](MAP.md) · [Six questions](chapter.json) · [Gallery](../index.html)

You have two drawings of the same number. They could have come from **17 or 38**. A colleague offers to put the columns in a standard order. The result by itself could have come from six numbers. In your hands it picks out **17**.

Try the [offline page](index.html). Choose **Add 39**, then check **I also kept the sign comparison**. Switch the secret from 17 to 38. The same correction to the list of possible numbers leaves one earlier answer intact and reopens another.

## Draw it by hand

Use one sheet for remainders modulo 7 and one for remainders modulo 11. On each sheet plot every pair of remainders that satisfies

$$y^2=x^3-d^2x.$$

Stack a dot for every solution in each original column $x$. To align the sheets, put the dots from column $du$ under label $u$. The reader has both original lists of counts and wants both ordered aligned lists. The parameter $d$ is a positive integer up to a shared limit $D$, excluding multiples of either prime.

| Source | Raw counts at 7 | Raw counts at 11 | Aligned counts at $u=2$ for 7 and 11 | Signs agree? |
|---:|:---|:---|:---|:---|
| 17 | 1021102 | 12000112220 | 2 and 2 | Yes |
| 38 | 1021102 | 12000112220 | 2 and 0 | No |
| 39 | 1021102 | 12000112220 | 0 and 2 | No |

Why do the original drawings agree? Squaring any of the three numbers gives remainder 58 modulo 77. Yet the same label $u=2$ asks for a different original column on at least one sheet.

At limit 38 there are 30 possible sources. **Every one** is ambiguous given either view alone and identified by the two together. If all that survived was a sign comparison alongside the raw counts, correcting a mistaken limit of 38 to 39 leaves 29 of the 31 cases settled. The two that need attention are 38 and 39. An independently established bound of 38 would still count as evidence. This experiment deliberately replaces the bound.

## What the two primes do

Let $7\le p<q$ be primes, both congruent to 3 modulo 4. Put $M=pq$. The sender knows $d$. The receiver knows the primes, interval, coordinate convention and raw rows. Count only extra fixed-width message bits in the worst case with a shared decoder.

| Limit | Bits needed | What changes |
|---|---:|---|
| $2D<p+q$ | 0 | No two sources share the same raw pair. |
| $p+q\le 2D<M$ | 1 | A tie occurs. Whether the two signs agree resolves every tie. |
| $M\le 2D$ | 2 | Three different answers fit one reading. Sending both signs always suffices. |

**One sheet.** Write $\chi$ for the quadratic character, which distinguishes zero, nonzero squares and nonsquares. Counts are one plus the character of the right hand side. The three columns with exactly one dot are $0,d,-d$. So the full raw row determines $d$ up to sign. Substitution gives

$$N_d(du)-1=\chi(d)\chi(u^3-u).$$

The aligned row tells us exactly $\chi(d)$, already visible at $u=2$ since 6 is a unit. Opposite representatives have opposite characters at these primes. At a prime congruent to 1 modulo 4 they have the same character, so that sheet alone requires no extra bit to align.

**Two sheets.** If $a<b$ give the same raw rows, each prime divides their sum or their difference. When one prime divides each, $2b=(a+b)+(b-a)\ge p+q$. When both divide the same expression, its size is at least $M$. The first tie is $(q-p)/2$ with $(q+p)/2$. Below half a period, a tie between distinct inputs flips exactly one sign. That explains the one-bit comparison.

**At the midpoint.** The two neighbors of $M/2$ have opposite signs on both sheets. Mix one residue from each by the Chinese remainder theorem and take the smaller of that representative and its complement in $M$. It gives a third source below the midpoint, with another answer. Three labels already need two bits. The [price proof](Price.lean) handles arbitrary deterministic encoders, including ones that depend on the reading.

**The fourth answer arrives later.** The sharp threshold is $2D\ge M+2p+q$. At 7 and 11 the first group is 26, 37, 40, 51. The [arithmetic proof](Corners.lean) works with a pair $0<a<b$, sharing the raw rows, with $a+b<M$ and $M-a\le D$. Here is the link to the four answers. The four distinct unit representatives are $a,b,M-b,M-a$, since complements flip both signs and $a,b$ differ in just one. Conversely, four answers require all four signed representatives. Taking their least positive residues preserves the limit. The two smallest give this pair because the other two are their complements. Now $b-a$ and $M-a-b$ are positive multiples of different primes. Their sum is odd, so one multiplier is even. Thus $M-2a\ge 2p+q$. Equality is attained with $a=(M-2p-q)/2$ and $b=a+q$.

## One word works at every limit

The sender can work from the two aligned rows alone. Look at column 2 on each and write down two yes/no bits in order.

1. Are the counts equal?
2. Does the first row have two dots here?

Both counts are either 0 or 2. Below the midpoint, changing just one sign flips just one count and changes the first bit. With both bits the receiver can reconstruct both counts. The [prefix theorem](Strip.lean) proves that taking the first 0, 1 or 2 bits according to the width table preserves exactly the requested distinctions given the original reading. The word itself is independent of the limit. Choosing how much to send uses the agreed limit.

For 7 and 11 both sheets have 6 as a nonsquare. The first bit therefore equals the sign comparison on the page. At other prime pairs it may instead be its complement. If a reader already knows that comparison, the second bit alone resolves any remaining sign ambiguity.

## Exactly what travels

The raw and aligned rows together determine exactly $d$ modulo $M$. On the declared interval **every successful message** for this receiver forces the exact source at $d$ precisely when

$$d\le M\quad\text{and}\quad D<d+M.$$

Outside that condition, another allowed number one period away gives the same two views. For instance 1 and 78 agree, while 17 gets its first double at 94. A more revealing message could still separate them.

The general [disclosure lemma](../../CleanPeaches/Translation/Disclosure.lean) explains why this test works. Any decoder lets the receiver draw every conclusion licensed by the retained reading and correct answer together. Conversely, take any working code, pick a representative per (reading, answer) pair, and send the representative's code. This uses the same alphabet, still works, and adds no distinction inside any such pair. The construction assumes the sender can use the reading. The proof makes no efficiency guarantee. Exact inference on this board says nothing about outside knowledge, probabilities or permission to disclose.

## Replay

From the repository root, Python 3.10+ can check the finite examples without Lean. The Rust step checks the actual reader. The last command uses the [pinned Mathlib-only environment](../../openai-math/README.md#replay-with-mathlib) and temporary build products.

~~~sh
python3 -B examples/two-primes/check.py
cargo build --locked --manifest-path reader/Cargo.toml
python3 -B examples/two-primes/check.py --reader reader/target/debug/clean-peaches-reader
python3 -B examples/two-primes/replay.py
~~~

To send a finite board to the optional [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches) reader, set `CLEAN` to that checkout. The board contains the source identities and both sets of answers. It belongs on the checking side. The sign comparison here is a specified mathematical bit. A reader's numerical labels can change when a table changes.

~~~sh
python3 -B examples/two-primes/check.py --board 39 | python3 -B "$CLEAN/reveal.py" - aligned --sensitive source --keep parity --case d38
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/two-primes/chapter.json --shelf dots.eleven dots.sign dots.price dots.four dots.source dots.exact
~~~

## Open

At three primes the shared first bit can fail. [Try a two-color triangle](triangle.html) or [follow 107, 108 and 115](THIRD.md). What access does a sender need to keep the message short at other triples?
