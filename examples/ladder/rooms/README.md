# The counter gap

[Chapter](../README.md) · [Proof map](../MAP.md) · [Earlier histogram](../../mixed/rooms/README.md)

Room B followed a different question about the same three designs. Take a known positive multiple of six visits. This experiment loses **up to three** consecutive stored entries. Once the list is damaged, can a reader identify its design by adding a fixed number of points per surviving residue modulo seven and keeping a single remainder?

| Information supplied at the end | Points in order of residues 0 through 6 | Working moduli for the displayed rule |
|---|---|---|
| No loss count | −3, 3, −3, 0, −4, −4, 0 | Every modulus at least 26 |
| Did exactly three entries disappear? | −2, 5, −2, 0, 1, 1, 0 | 20 and every modulus at least 22 |

[Range](Range.lean) checks the constructions. Modulus 21 fails for this task even with the full loss count available. A count of possible labels alone would miss the failure.

[Transport](Transport.lean) links the possible differences to six visits. [Merges](Merges.lean) and [Ceiling](Ceiling.lean) classify the ways of merging seven bins into fewer bins. At four losses even the full histogram can fail. The exact lower searches below concern additive rules with one fixed weight per residue.

## Independent finite searches

In this directory compile [search.rs](search.rs) with Rust 2021 and compare its output with [differences.py](differences.py). Use a fresh temporary directory for the binary and output. From a POSIX shell one possible replay is

```sh
work=$(mktemp -d)
rustc --edition=2021 -O -C overflow-checks=yes search.rs -o "$work/search"
"$work/search" > "$work/weights.txt"
python3 -B -S differences.py --rust-output "$work/weights.txt"
```

Both programs agreed on all 47 tested settings. Without the loss count the search covered moduli 1–26. With the count it covered 1–21. At 26 without a count, 24 weight assignments work. At 20 with a count, 160 work. Checking binary tags at 20 leaves eight assignments with the tag for exactly three losses, up to relabeling the bit.

Rust builds the actual subset sums and counts assignments eliminated by each incompatible prefix. Python builds the survivor histograms by omitting the known gaps and solves the difference constraints. The comparison checks both lists of winning assignments. The exhaustive searches are separate from the Lean proof replay.
