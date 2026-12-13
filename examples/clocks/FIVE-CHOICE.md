# Which branch gets a visitor first?

[PairDelay](README.md) left open the branch that misses the
partner’s last odd step. This reader uses the same four-and-one
blocks and one more piece of the terminal value x. Keep k ≥ 3
and x after 12k steps. Assume x modulo 1,024 is 453 and the
original start reads 0 or 1 modulo 3^d. The allowance d counts
extra odd moves. Every positive start below the original qualifies
as a candidate and has its own clock.

| Blocks | x modulo 2,048 is 453 | x modulo 2,048 is 1,477 |
| ---: | --- | --- |
| 3–4 | First at 12k+8 | First at 12k+8 |
| 5–8 | First at 12k+10 | First at 12k+10 |
| 9 | First at 120 | First at 121 |
| 10 or more | Still clear at 12k+13 | First at 12k+13 |

At nine the extra bit favors the first column. From ten onward it
favors the second. Before nine, asking for that bit cannot help
answer the meeting question.

## Try it

[FiveChoice.lean](FiveChoice.lean) runs with Lean 4.33.1 alone.
The first argument is k. Supply the optional terminal remainder for
the more detailed reading.

```sh
lean --run FiveChoice.lean
lean --run FiveChoice.lean 9
lean --run FiveChoice.lean 10 1477
```

The inputs are observations about a path. The tool does not infer
them from a full starting number. [FiveChoiceProof.lean](proofs/FiveChoiceProof.lean)
checks the decision at the displayed deadline. Whenever it says
“Open”, the opposite reading occurs even after choosing the
ternary label and a positive orbit component.

For the older example 35,122,735 the first visitor is at 71.
The partner selected from the repeating pattern joins at 171.
That specific example is a different subfamily of the missed
branch. [Proof replay](README.md#optional-proof-replay).

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/EXIT-FIVE.md) · [All clock examples](README.md)
