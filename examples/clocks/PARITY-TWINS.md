# Same 137 parities. Was there an earlier meeting?

[One file](ParityTwins.lean) runs with plain Lean 4. No setup beyond
Lean, no network, no local records. The optional argument sets how
many shortcut parities the two starts should share.

```sh
lean --run ParityTwins.lean
lean --run ParityTwins.lean 352
```

## What does the receiver get?

Take the ordinary Collatz rule. An even number halves, an odd
number becomes three times itself plus one. For the parity message,
compress each odd step together with its compulsory halving. A letter
tells us whether the next input to this shortcut was odd or even.

The default pair sends exactly the same 137 letters, then different
letters at position 138. Both starts also leave remainder 59 on
division by 2,187. Now ask about a *different* path.

**How early can a smaller checkpoint meet mine?** A checkpoint is a
number with remainder 5 on division by 12. Both paths have their own
ordinary clocks. The allowance is how many extra odd updates the
checkpoint may spend by the meeting.

| Same message from either row | 11 extra odd moves | 12 extra odd moves |
| --- | ---: | ---: |
| A | Step 31 | **Step 3** |
| B | Step 31 | Step 31 |

A starts at 1,825,102,951,421. Here is the earlier meeting on A.

```text
1,825,102,951,421  ──  3 steps,  1 odd ──┐
                                         ├── 1,368,827,213,566
  900,268,869,161  ── 33 steps, 13 odd ──┘
```

The price difference is exactly twelve. With eleven the two rows
still agree. At twelve, keeping more forward parities cannot solve
the general problem. For **any** chosen finite length we can pick
a new B with a matching message and the same disagreement.

## One bit that does the job

On these two progressions keep the answer to **“Is the starting
number 4,433 modulo 6,561?”** A says yes. B says no. That bit
settles all deadline questions on this pair for allowances zero
through twelve. If the allowance stays below twelve, either row
gives the same answer without the bit.

The [Lean proof](proofs/ParityTwinsProof.lean) checks the generator, the
split point and the decoder. It applies Lean PEACHES
[OpenAt](../../CleanPeaches/Translation/Permits.lean)
to show why the earlier message leaves the answer open. If we keep
the starting number itself, the one-bit answer is already recoverable
from it. If we keep only this message, the missing bit matters.

[Proof replay](README.md#optional-proof-replay)
The program walks the displayed meetings. Its companion proofs
exclude earlier meetings. The example is optional.

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/PARITY-TWINS.md) · [All clock examples](README.md)
