# When more time brings a question back

[Plain Lean reader](FourthCard.lean) · [Why its answers follow](proofs/FourthCardProof.lean) · [Count both changes](proofs/FourthChanges.lean) · [Replay](README.md#optional-proof-replay)

Suppose I tell you only that a number is **5 modulo 12**, and that it has remainder **4,613** on division by **1,594,323**. Can a smaller number of the same checkpoint class meet it? The visitor has its own clock and may spend up to twelve more odd moves than the target by the time they meet.

**Through target tick three the answer is no. Through tick four it is open.** The record hasn't changed.

| Starting number | Through 3 | Through 4 |
| ---: | --- | --- |
| 6,381,905 | No | Yes |
| 63,777,533 | No | No |

Both leave the specified remainder. The first reaches 14,359,288 at tick four. A smaller visitor from 3,148,001 arrives at the same value at its tick 34. The second target admits no such visitor by tick four, at any allowed visitor time.

Try the opposite change. Remainder **161,969** allows starts 38,425,721 and 6,539,261. Only the second admits a visitor by tick three. At four the answer is yes for every start with that reading.

## Which starts are on the card?

The full domain includes all checkpoint starts. The narrower one excludes starts congruent to 77 modulo 96, since those reach a smaller checkpoint by a straight halving at tick four. Other filters in the research grid are outside both definitions.

For remainder **29**, the full answer at four is open. The number 29 misses. The number 25,509,197 reaches 9,565,949, itself a smaller checkpoint. Remove the 77 class and the answer becomes no. This is why a portable answer has to carry the domain it was checked against.

## Try it

```sh
lean --run FourthCard.lean
lean --run FourthCard.lean --read 4613
lean --run FourthCard.lean --target 6381905
```

The standalone reader uses plain Lean 4. The proof client connects it to the ordinary Collatz definitions and the public Lean PEACHES `Permits` and `OpenAt` predicates. It checks both directions. An open result has competing compatible starts. A definite result holds for every compatible start. The `--target` line reports what happens to one fully specified start.

Under the narrower domain, **4,011** readings change from no to open, and **16,847** from open to yes, out of 531,441 readings. The [count proof](proofs/FourthChanges.lean) works on the reader's own classification. A missed deadline leaves the later orbit open.
