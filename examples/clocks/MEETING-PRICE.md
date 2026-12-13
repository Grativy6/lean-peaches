# Seven halvings. What did the meeting cost?

[MeetingPrice.lean](MeetingPrice.lean) is a single-file example
for plain Lean 4. It takes rise lengths. It needs no account,
connection, project imports or local recording.

```sh
lean --run MeetingPrice.lean
lean --run MeetingPrice.lean 11 12 15 21 26 137 158
```

## Ask the same question twice

A smaller checkpoint can meet a Collatz path at a value both paths
visit. The clocks start separately. Each odd operation on the original
path buys the other path one odd operation too. Allow six more on
the smaller path. Halvings are free for this comparison.

Take the top after the specified rise as the reference point. A
sender reports **“First meeting after seven halvings.”** Can the
receiver tell whether the same meeting time was available without
any extra odd moves?

| Rise | First meeting | Original odd moves | Partner odd moves | Minimum extra |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 7 past step 44 | 20 | 3 | 0 |
| 15 | 7 past step 50 | 23 | 29 | 6 |

Both reports are accurate. The relative time alone leaves the cost
open. A different partner might cost less, so the expensive case
needs a proof excluding every cheaper arrival. The proof does so.

One bit suffices on **all the named rows with a first meeting
in the first twelve halvings**. Did the smaller partner built
from 9,257 begin to line up with the original at that time, fifteen
ticks later on its own clock, with six extra odd moves? This can be
calculated from the rise alone. A yes means the six extra moves
are necessary. A no means the time is already available for free.
If we keep the full rise length, we can calculate the answer again.

## The 158-rise answer changed

The first calculation gave the interval 387 through 415. The
[all-visitor test](ONE-VISITOR.md) now proves that the first
time really is 415 at allowance six. Exactly one smaller checkpoint
qualifies and it arrives at 430. At 137 rises the reader still
reports bounds.

The two answers go on separate lines. An absent alignment on
this fall says nothing about the ultimate fate of either path.

[Proof of the reader, including the one-bit result](proofs/MeetingPriceProof.lean)
· [Lean PEACHES layer](../../CleanPeaches/Translation/Permits.lean)
· [proof replay](README.md#optional-proof-replay)

The domain is the selected even-index progressions on address
852,989. Changing the starting class, definition of a checkpoint
or allowance changes the question. The example is optional. No
host behavior or action permissions change.

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/FIRST-415.md) · [All clock examples](README.md)
