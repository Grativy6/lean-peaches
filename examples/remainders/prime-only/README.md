# After the sixth tile

[Try the pattern](index.html) · [Proof and replay](PROOF.md) · [Six CLEAN questions](questions.json) · [Proof map](../MAP.md)

15 December 2026 · Room A for Chris Pang, in the prime workshop.

**If the old questions asked for remainders and every natural number is allowed, any unsupported new question already fails on two entries versus those two plus one.** That promise can disappear on a restricted roster.

## Look at the seam

A reader sees a list of possible inputs. For each prime, save its one forced remainder if there is one. Otherwise save “open”. Keep the empty list separate. The next reader gets those answers and a rule for assigning labels. Can they tell whether the label is forced, and which one?

| Input | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Label, repeating 012310 | 0 | 1 | 2 | 3 | 1 | **0** | **0** | **1** |

At inputs 0 through 5 alone, every one of the 64 possible subsets passes the comparison. The two zeros lie at 0 and 5, so a forced remainder of 0 at prime 5 recognizes them. The two ones lie at 1 and 4, recognized by 1 modulo 3. A prime larger than 5 can recognize the remaining singleton positions.

Keep going. At **5 and 6** both labels are 0. The two inputs are consecutive, so every prime is already open. Add **7**. No old prime answer can change, yet the new label becomes open. The pair even has the same full remainder record as the triple.

**Change just the last tile to 2.** The pattern 012312 now works everywhere. If the list is nonempty, use these old tests.

| New label | Exactly when the old answers force it |
| --- | --- |
| 0 | Even and 0 modulo 3 |
| 1 | 1 modulo 3 |
| 2 | 2 modulo 3 |
| 3 | Odd and 0 modulo 3 |

If none applies the answer is open. Consistently **renaming** the old failing pattern leaves its failure in place. Across all 4,096 six-tile patterns on four labels, 160 work for every natural input. Exactly 24 others pass on the first six inputs alone. They are the 24 renamings of the original.

## How large a prime could matter?

For a question with at most **q** possible labels, if the old prime verdicts always suffice, then primes through **q** already suffice. In particular, a yes/no decision on every finite list of natural numbers survives exactly when its underlying rule depends only on parity. A remainder at a prime q may actually require that prime. [Why the cutoff works](PROOF.md#the-prime-cutoff).

This bound assumes **all natural inputs**. Pick just 5, 45 and 104 from the Quiet group in the [two-visit example](../../two-primes/RETURN.md). Ask “is the source 5?” Prime 59 alone decides this question on that roster. The two other inputs both leave residue 45. Removing 59 loses the distinction between {45,104} and {5,45,104}. A two-answer question can need a large prime here.

## Why two tiny lists can fail to expose an edit

Restrict inputs to 1, 2, 3 and 6. Ask “is it 2?” Start with **1, 3 and 6**. Their gaps from 1 are 2 and 5. No prime divides both. Adding 2 changes no prime verdict, yet “no” becomes “open”.

Try starting with only two of the original three. Each pair has a witness against adding 2. At 1 and 3 the witness is parity. At 1 and 6 it is 1 modulo 5. At 3 and 6 it is 0 modulo 3. [The prime-product construction](PROOF.md#sparse-inputs) makes the number of required entries arbitrarily large while keeping one Boolean question.

## Two promises that cross

[The published transformation theorem](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/examples/remainders/TRANSFORM.md) starts with every positive modulus and asks for every modulus after applying a function. Change both ends to primes only. Neither guarantee implies the other.

| Numeric edit | All moduli in and out | Primes in and out |
| --- | --- | --- |
| The wave 0,1,2,1 repeated | Works | Fails |
| Twice the remainder at 3 | Fails | Works |
| A fixed nonnegative integer slope and offset | Works | Works |
| Any function of parity alone | Works | Works |

**The wave.** The [visit-two lists](../README.md) {54,62} and {54,62,68} look identical to all primes. The wave gives {2,2} and {2,2,0}. Now modulo 3 the first forces 2 and the second stays open. A full input record kept their different periods 8 and 2.

**Twice the remainder at 3.** The old lists {0,2} and {0,2,4} give identical answers at every modulus. Their images {0,4} and {0,4,2} disagree on whether 0 is forced modulo 4. At prime 2 every output is even. At every odd prime the only possible outputs, 0, 2 and 4, remain distinct. The original verdict at 3 therefore supplies exactly what that prime question needs.

**Both promises at once** hold precisely for an affine function or a function of parity alone. If the input has only prime verdicts and the output must cover **all** moduli, only functions of parity survive. [Lean proofs and the exact scope](PROOF.md#changing-the-record).
