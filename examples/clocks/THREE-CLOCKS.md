# Three clocks, one more digit

[ThreeClocks.lean](ThreeClocks.lean) runs with plain Lean 4. It has
no imports, network access or local record store. The numeric argument
asks how many matching shortcut parities to walk, from 0 to 4096.
The proof works at any finite length.

```sh
lean --run ThreeClocks.lean
lean --run ThreeClocks.lean 4096
```

A smaller checkpoint is a positive integer congruent to 5 modulo
12 below the original start. A meeting happens when both paths
visit the same value. They have separate clocks. Each extra odd
step on the smaller path uses one unit of allowance. The meeting
time is counted in ordinary steps from the original start.

## What happened to 137?

All four starts in the demo share the requested forward parity
record. At six extra odds they all first meet at tick 415. At
eleven the results separate.

| Index modulo 243 | First at eleven | Smaller path's tick |
| ---: | ---: | ---: |
| 53 | 3 | 31 |
| 150 | 19 | 47 |
| 129 | 415 | 430 |
| 137 | 415 | 430 |

The fourth result used to be an interval, 21–415. We now know
**415 is first**, even at allowance twelve. The demo walks the
positive examples. The [proof](proofs/ThreeClocksProof.lean) connects
the answers to the exclusions in the pinned Collatz source.

## Ask with a partial record

The four numbers after `--read` give the modulus, the remainder
of the original start, the extra odd steps allowed and the deadline.
Try the same reading of the fourth row with two deadlines.

```sh
lean --run ThreeClocks.lean --read 531441 463703 11 414
lean --run ThreeClocks.lean --read 531441 463703 11 415
```

**NO** becomes **OPEN**. The full fourth row has a known binary
choice. Its remainder alone leaves that choice open. At tick 414
neither arm can have a visitor. At 415 one arm can.

At allowance twelve something more surprising happens. A smaller
checkpoint can reach a larger start while the larger start stays
right where it is. Try a deadline of zero.

```sh
lean --run ThreeClocks.lean --read 531441 487760 12 0
lean --run ThreeClocks.lean --read 1594323 487760 12 0
lean --run ThreeClocks.lean --read 1594323 1019201 12 0
lean --run ThreeClocks.lean --read 12 0 12 0
```

| Reading | Result | What the receipt permits |
| --- | --- | --- |
| 487760 modulo 3^12 | OPEN | Both answers have actual examples. |
| 487760 modulo 3^13 | YES | Every matching start has a visitor at zero. |
| 1019201 modulo 3^13 | NO | No matching start has one at zero. |
| 0 modulo 12 | OUTSIDE | No start in this family sends that reading. |

The two middle remainders give exactly the same first reading.
One more ternary digit distinguishes them. In the Collatz checkout,
`python3 -B scripts/allowance.py --read 531441 487760 12 0` prints both starts.

## What was checked

The boundary is n(t) = 852989 + 8957952t, with t congruent to the
index printed in the program's source modulo 2^237. The tool accepts
positive moduli, remainders below the modulus, allowances 0–12 and
deadlines 0–415. The two binary arms and 729 ternary residues give
1,458 combinations. For every compatible combination there are
arbitrarily large actual starts. Every result concerns possibility within this family.

The program implements both possible answers as separate bits.
The companion proves that an OPEN result is exactly the existing
Lean PEACHES `OpenAt` condition for a reachable reading. The
impossible-record result has its own proof.

[Proof replay](README.md#optional-proof-replay)
· [Earlier one-visitor example](ONE-VISITOR.md).

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/TWELVE.md) · [All clock examples](README.md)
