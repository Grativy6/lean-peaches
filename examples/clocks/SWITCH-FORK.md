# The moving bit

[Try it offline](SwitchFork.html) · [Plain Lean](SwitchFork.lean) · [Proof of the translation](proofs/SwitchForkProof.lean) · [Replay](README.md#optional-proof-replay)

Both cards begin with **32,757**. Both keep the same old label, the same climb length of ten and all sixteen low bits. Both have a smaller visitor. Can you tell which clock pairs will line up?

Press **Keep one more bit**. Record A still reads 32,757. B reads 98,293. That difference of 65,536 picks the two clocks. Open each start to see the paths meet. The full start stays out of the calculation of what the partial record permits.

Now leave seventeen bits in place and increase the climb length to eleven. The selected pair changes, and the previously adequate width no longer suffices. Alternatively, keep zero low bits and click **Keep the deciding bit**. The separate one-bit record works at every climb length.

## What the receiver knows

Let T halve an even number and send an odd number n to 3n + 1. The starts in this experiment have the form n = 231413 + 4478976t. The reader knows the family, the old label s = t modulo 6561 and the exact climb length r. If x is the sixth ordinary iterate of n, then r is the number of times x + 1 divides evenly by two. Equivalently, r = 6 + the number of factors of two in 113 + 2187t.

| Question | Information needed beyond the family, label and climb length |
| --- | --- |
| Does one of the displayed meetings work with no extra odd moves? | None. Both possible exits have a smaller checkpoint. |
| Which clock pair works? | Bit r + 6 of n, counting the units bit as zero. |
| If the saved observation is just n modulo m, does it settle the choice? | Exactly when 2^(r+7) divides m. A complete n corresponds to m = 0 in Lean. |
| What was the full start or the earliest meeting? | These claims are outside the one-bit result. |

When the bit equals r modulo 2, the upper visitor (n + 5)/2 and the start meet at visitor step 2r + 7 and target step 2r + 8. Otherwise the lower visitor (n − 13)/8 meets at visitor step 2r + 4 and target step 2r + 7. Both use exactly the target's odd-update count at their winning clocks. Selecting a formula needs much less information than evaluating it at the original n.

## Why every smaller reading can fail

Write t = s + 6561k. For a positive modulus m write m = 2ᵈw with w odd. If d ≤ r + 6, add 2^(r−5)w to k. The label s stays fixed. The start increases by 2^(r+6) · 14348907w. That change is divisible by m, leaves the climb length unchanged and flips bit r + 6. This works at **every** such reading. Even a very large odd modulus misses the distinction.

For the converse, divisibility by 2^(r+7) gives the deciding bit by taking a further remainder. The proof uses the public Lean PEACHES `Permits`, `OpenAt` and `Decodes` definitions. See `exists_visit`, `open_iff`, `one_bit` and `playback` in the [proof](proofs/SwitchForkProof.lean). A zero-bit answer about existence can coexist with two possible answers about the clock.

## Replay

```sh
lean --run SwitchFork.lean
lean --run SwitchFork.lean 61 210013 137
```

The indices are nonnegative integers. The reader uses plain Lean 4. The proof uses this checkout and [Collatz Marks 16be061](https://github.com/Grativy6/lean-collatz/tree/16be061f3c6538be07f32427650c8d9e0d6b0791). The browser computes with integers and has no external dependencies.

The same distinction appears in [the prime walks](../prime-ribbons/Look-Again.html). The right place to look can carry one choice that a complete endpoint misses. This is an analogy between two separately checked examples.
