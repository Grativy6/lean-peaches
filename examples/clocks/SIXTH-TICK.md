# When the same bit means two things

[Run the reader](SixthTick.lean) · [Check the translation](proofs/SixthTickProof.lean) · [Replay](README.md#optional-proof-replay)

Every starting number here leaves remainder 5 modulo 12. Halving counts as one tick. An odd step triples the number and adds one. We ask if some **smaller** starting number of this kind meets the target by the target’s sixth tick. Each path has its own clock. On arrival, the visitor can have used no more odd steps than the target.

Suppose the only thing on the card is the remainder modulo 64. There are 16 possible readings. Fourteen settle the question on their own.

| Remainder | What we know |
| --- | --- |
| 13, 29, 37 or 45 | A visitor exists. |
| 1, 9, 17, 21, 25, 33, 41, 49, 57 or 61 | No visitor meets this deadline and allowance. |
| 5 | All these targets have visitors except the number 5 itself. |
| 53 | A visitor exists exactly when the remainder modulo 128 is 53. |

At **53**, one more binary digit separates 53 from 245. At **5**, no fixed number of low digits can do the job. A single yes or no still suffices if it records whether the original number exceeded 5.

The example at 5 comes straight from the loop. The paths from 389 and 293 meet at 220 after six and three steps. The target 389 and the number 5 leave the same remainder even modulo 384. There is no smaller checkpoint below 5.

```sh
lean --run SixthTick.lean
lean --run SixthTick.lean --remainder 5
lean --run SixthTick.lean --target 389
```

The standalone reader needs only Lean 4. The separate proof shows that the classification agrees with the ordinary Collatz question at every checkpoint and that exactly the two stated readings are open. It uses Lean PEACHES’ existing `Decodes` and `OpenAt`.

**What the reader earns.** A visitor rules out a least failing checkpoint. A miss at six lets us keep looking. It gives no evidence of an orbit that fails to reach 1.
