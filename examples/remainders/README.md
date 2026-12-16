# One more power

[Open the experiment](index.html) · [Proof map](MAP.md) · [Change the question](TRANSFORM.md) · [Gallery](../index.html)

[**How many primes for row 210?**](routes/PASCAL.md) · [Two teams](routes/PAIRING.md) · [Six reports](routes/index.html)

[**When a copy counts**](ORIGINALS.md) · [After the sixth tile](prime-only/README.md) · [Try Room A’s pattern](prime-only/index.html) · [Test Room B’s distances](../two-primes/distance/index.html)

[**Which four?**](LINKS.md) · [Remove a name from 0, 2 and 5](after-one/index.html) · [Try 29 after 17](after-one/LEDGER.md)

Take the three numbers **450, 300 and 180**. Can we set aside 180 if someone might later ask for a remainder? It depends on which questions they can ask.

A verdict is one of three things. No value fits, exactly one remainder is forced, or several remainders fit. In the middle case the remainder itself matters.

| Modulus | 450 | 300 | 180 | Would losing 180 change the verdict? |
|---:|---:|---:|---:|---|
| 2 | 0 | 0 | 0 | No |
| 3 | 0 | 0 | 0 | No |
| 5 | 0 | 0 | 0 | No |
| 7 | 2 | 6 | 5 | No. Both lists are open. |
| **25** | **0** | **0** | **5** | **Yes. The short list falsely forces zero.** |

The difference between the first two entries is 150. Its only prime factors are 2, 3 and 5. At every other prime, those two entries already disagree. So **every prime verdict survives**. At the next exponent, 4 needs 450, 9 needs 300 and 25 needs 180.

## Two rows today, arbitrarily many tomorrow

Choose any finite set of primes containing 2 and 3. Let $M$ be their product. Choose a depth $k\ge1$. For each prime $p$ on the list, make one row

$$x_p=M^k\,(M/p).$$

For every prime $q$ and every exponent from 1 through $k$, keeping just rows 2 and 3 gives the same verdict as keeping the entire list. Their difference is $M^k(M/6)$. A prime on the list divides every row at least $k$ times. A prime outside the list does not divide even the difference between these two rows. A single row would lose that disagreement.

Now allow exponent $k+1$. At modulus $p^{k+1}$, every row other than $x_p$ gives zero. Row $x_p$ has only $k$ factors of $p$. Omitting it changes the verdict. This applies to every row.

[NextPower.jump](NextPower.lean) proves this for arbitrarily large lists at every positive depth. The price counts **retained original rows**. The values grow with the roster. No claim about optimal bit length follows.

## Two integers for the verdicts

If a calculated record is acceptable, keep the **period** $g$, the greatest common divisor of all differences, and a **base** $a$, any input reduced modulo $g$. Empty input has its own state. If all inputs agree, $g=0$ and the base is their exact value.

For any positive modulus $m$, there is one remainder precisely when $m$ divides $g$. It is $a\bmod m$. If $m$ does not divide $g$, the answer is open. The 450, 300 example has base 0 and period 150. With 180 restored it has base 0 and period 30.

Room A found a smaller control by continuing the [scheduled visits](../two-primes/RETURN.md) at limit 108. Keep signs −−+ at 7, 11 and 19. Alternate Seven and Quiet three times. At a total movement allowance of 17 the candidates for visit two are 54, 62 and 68. In the table the input lists themselves can be checked without any travel model.

| Values | Base | Period | Modulo 4 | Modulo 8 |
|---|---:|---:|---|---|
| 54, 62 | 6 | 8 | 2 | 6 |
| 54, 62, 68 | 0 | 2 | Open | Open |

[PrimeTest.hidden68](PrimeTest.lean) checks that **only 4 and 8** distinguish these two lists by this decision rule. The base 6 is a calculated representative. Neither input list contains 6.

To combine records $(a,g)$ and $(b,h)$, take the new period $d=\gcd(g,h,|a-b|)$, then reduce $a$ modulo $d$, retaining it unchanged if $d=0$. An empty input contributes no constraints. [Residue.pack](../../CleanPeaches/Translation/Residue.lean) proves agreement with summarizing the concatenated list. Two records agree on every positive modulus exactly when they are equal, including the distinction between absence and presence. Knowing all prime-power verdicts already suffices. If two nonempty records differ, the smallest positive modulus that detects a difference is a prime power.

## Carry it through another visit

A courier can be at different positions with different distances already paid. The target is a natural number attached to the earlier history. We may choose its modulus **after** adding visits. Reaching a future position costs the distance to it, added to the price already paid.

At each original endpoint and price, collect the record for all rows able to reach that endpoint for that price or less. Compare it with the contribution of strictly cheaper rows that can get there. Keep the calculated record at this endpoint and price exactly when it changes.

Why is that safe? If a remainder claim fails, take a cheapest row witnessing the failure among rows that can make the trip. At its own endpoint, any cheaper row that could contradict the claim could have continued in its place. That contradicts the choice of witness. So this change is recorded. Conversely, every contribution to a saved record can follow a shared continuation at the stated cost or less.

[Residue.minimum](../../CleanPeaches/Translation/ResidueUse.lean) proves that the resulting list has minimum row count among equivalent lists of these **calculated records**, when every destination is available as a test. The travel law uses nonnegative integer costs, free stays, the triangle inequality and positive travel between distinct stops for the minimum claim. A restricted menu of future visits or a different record type can change the price.

This calculation preserves the verdict for each modulus. It cannot list every possible remainder of an open question, establish a real movement rule, or license linking visits.

## Check it

From the root use Python 3.10 or newer. The final step needs the [Mathlib-only setup](../../openai-math/README.md#replay-with-mathlib).

~~~sh
python3 -B examples/remainders/check.py
python3 -B examples/remainders/check_originals.py
python3 -B examples/remainders/prime-only/check.py 012310 --census
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/remainders/chapter.json --shelf modulus.depth modulus.summary modulus.first modulus.travel modulus.change modulus.square
python3 -B examples/remainders/replay.py
~~~

With `CLEAN` set to the [companion repository](https://github.com/Grativy6/clean-peaches) the same receiver can check the full and short boards.

~~~sh
python3 -B examples/remainders/check.py --board 3 | python3 -B "$CLEAN/residues.py" - value --end position --spent paid --mod 2 3 5 25
python3 -B examples/remainders/check.py --board 3 --two | python3 -B "$CLEAN/residues.py" - value --end position --spent paid --mod 2 3 5 25
~~~

## Unresolved

How few tests are sufficient if a receiver has the original board and an independently fixed menu of possible future visits? That is a different price from retaining evidence. The [change-of-question theorem](TRANSFORM.md) concerns every finite list of natural numbers.
