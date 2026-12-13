# The target takes three steps

[MovingCut.lean](MovingCut.lean) runs in plain Lean 4, with no imports
or recorded history. Try it with no arguments.

```sh
lean --run MovingCut.lean
```

Pick a target leaving remainder 5 modulo 12. A visitor starts at
a smaller number with the same remainder. The two paths can take
different amounts of time to reach the same number. A visitor
may use twelve more odd steps than the target has used. The
question is which of the first four target positions can first
admit such a visitor, beginning at tick zero.

| Target | First target tick | One visitor | Visitor tick | They meet at |
| ---: | ---: | ---: | ---: | ---: |
| 137 | 0 | 125 | 18 | 137 |
| 802,697 | 1 | 395,945 | 31 | 2,408,092 |
| 6,653 | 3 | 3,113 | 20 | 4,990 |
| 19,138,529 | None through 3 | | | |

Any path reaching the second target position must have reached
the first one already. The third position admits new routes.

## Keep the reading, change the question

```sh
lean --run MovingCut.lean --target 6653
lean --run MovingCut.lean --target 19138529
lean --run MovingCut.lean --read 6653
```

The first two commands use actual targets. The third gives the
reader only the remainder 6653 modulo 1594323, or 3^13. The two
possible checkpoint residues modulo 8 lead to opposite answers.
The result is **OPEN**, with examples for both choices.

The example targets even agree modulo 3^14. For every finite number
of ternary digits there is a target agreeing with 6653 in all of
them that misses through tick three. The missing bit is whether
the target is 1 or 5 modulo 8. A checkpoint is already 1 modulo 4.

Try `--read 137` to see a reading where the extra bit makes no
difference. Each example stands for an entire family. The
[companion proof](proofs/MovingCutProof.lean) connects the two results
to PEACHES `OpenAt` on every checkpoint reading. A miss through
three still leaves later meetings open.

## See an actual visitor

The optional [Rust program](moving_cut.rs) runs the ordinary map
backward from each of the four target positions. It accepts a
positive checkpoint that fits in a 64-bit unsigned integer.

```sh
rustc --edition 2021 -O moving_cut.rs
./moving_cut 6653
./moving_cut 19138529
```

The displayed visitor is one witness. The program minimizes the
original target tick, with no requirement that the visitor be the
fastest. [Proof replay](README.md#optional-proof-replay)
· [The stationary test](DIRECT-COLUMN.md).

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/MOVING-CUT.md) · [All clock examples](README.md)
