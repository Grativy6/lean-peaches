# Three prices in column 137

[DirectColumn.lean](DirectColumn.lean) is a single file for plain Lean 4.
It needs no account, imports or local store. Start with the smallest
examples by choosing zero matching parities. Then ask for 137.

```sh
lean --run DirectColumn.lean 0
lean --run DirectColumn.lean 137
```

## The target stays still

A checkpoint is a positive number leaving remainder 5 modulo 12.
Can a smaller checkpoint reach the target with at most twelve odd
updates? An ordinary tick takes x to x/2 for even x or 3x+1 for odd x.
The smaller checkpoint can spend as many halvings as it needs.

| Target | Smaller checkpoint | Fewest odd updates | Fewest ticks | Twelve enough? |
| ---: | ---: | ---: | ---: | --- |
| 61,373 | 40,361 | 13 | 33 | No |
| 2,187,137 | 958,973 | 14 | 35 | No |
| 4,312,901 | 4,254,845 | 12 | 31 | Yes |

Every target in this table leaves **137 modulo 2187**. All three
even agree modulo 531441, giving 61373. The next ternary digit
separates the three rows. For these families one visitor attains
both minima. A different target can have other prices.

Changing the numeric argument shifts each pair along its own
progression. The targets can be made to agree for any finite
number of forward shortcut parities. The command walks up to 4096.
A shortcut folds the forced halving after each odd input into
that step. The visitor clocks in the table count ordinary ticks.

## What if only the column survived?

```sh
lean --run DirectColumn.lean --column 137
lean --run DirectColumn.lean --column 59
lean --run DirectColumn.lean --column 5
lean --run DirectColumn.lean --column 161
```

| Remainder modulo 2187 | Yes | No | What can a receiver say? |
| ---: | ---: | ---: | --- |
| 137 | 591 | 138 | Open |
| 59 | 1 | 728 | Open |
| 5 | 0 | 729 | No within twelve |
| 161 | 729 | 0 | Yes within twelve |

These counts are classes of six further ternary digits. Each
represents infinitely many starts. No probability model is assumed.
Column 161 is an example of a forced yes outside the surviving
parent grid.

A receiver in column 59 could guess no and be right in 728 classes.
One positive class prevents a universal no. Keeping more forward
parities alone cannot repair that loss. The [companion proof](proofs/DirectColumnProof.lean)
checks that the two-sided answer agrees with the existing PEACHES
`OpenAt` definition, even after any finite parity prefix is given.

## Ask about an actual target

```sh
lean --run DirectColumn.lean --target 137
lean --run DirectColumn.lean --target 61373
```

The first answer is yes. Two eligible visitors are 125 and 41.
The second answer is no within twelve, and the first line of the
table shows exactly what happens when the budget rises by one.

The optional [Rust control](direct_column.rs) follows ordinary
inverse steps and prints a visitor when available. It accepts
checkpoint targets that fit in an unsigned 64-bit integer.

```sh
rustc --edition 2021 -O direct_column.rs
./direct_column 137
./direct_column 6325167101
```

[Proof replay](README.md#optional-proof-replay)
· [The earlier two-clock question](THREE-CLOCKS.md).

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/DIRECT-SPECTRUM.md) · [All clock examples](README.md)
