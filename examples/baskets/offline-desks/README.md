# Seventeen offline marks

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try issuing quotes](index.html) · [Proof map](MAP.md) · [Common terms](common/Isolated.terms) · [Rust](rust/branches.rs)

## Human notes

Four offices lose their connection. They can issue up to nine copies of the same wording **in total**. Afterward a reader needs to distinguish the occurrences that actually happened. The quote carries one extra mark. The office and the local rank are used to print it, but neither travels separately to the reader.

**Seventeen marks are necessary and sufficient.** Five bits work. Four fail. Separate nine-mark ranges at the four offices would reserve 36 marks and cost six bits.

## Try the boundary

Select the ninth quote at A. The mark is 1. That same mark is waiting at B for its first issue.

- Nine at A is within the cap and all marks differ.
- Add B’s first and the same mark appears twice. Neither office made a local mistake.
- Choose Ten distinct. Three quotes at A, three at B, two at C and two at D carry ten different marks. A duplicate-only alarm would miss the overrun. Counting the complete issue log catches it.

The price comes from identifying distinct occurrences **inside each admitted history**. Identifying the source office from a detached mark under all possible histories would be a different question. The table itself shows two possible origins for mark 1.

## Exact result

Use p desks, each with a known, persistent index. Each desk can count its own occurrences of the wording beginning at one. The policy is fixed before work starts and uses only that desk index and local rank. Every allocation of prefix counts with total at most r is admitted. There is no common issue counter, delivery order, network, clock or transmitted desk label. Distinct wordings are separate registers.

For p positive the exact number of marks is

**max(r, p × floor(r/2) + (r mod 2)).**

With no desks or a zero total cap, no marks are needed. With one desk, r suffice and are necessary. A single possible mark needs zero payload bits if the register is already known.

## Why fewer marks fail

Any desk can issue all r copies. They need r distinct marks. Write h = floor(r/2). Take positions 1 through h at every desk. Each pair can coexist somewhere, even when the whole set cannot. Positions at one desk coexist by issuing up to the later one. Across two desks, positions i and j coexist exactly when i+j ≤ r. Every two early positions satisfy that test. All p×h therefore need distinct marks.

When r is odd, add the next position from one desk. It still coexists with every early one. This extra mark is the difference between sixteen and seventeen for four offices and nine issues.

## A matching layout

For two or more desks, arrange the offices in a circle.

1. Give every early position its own mark.
2. For an odd cap, give every middle position the same new mark.
3. Fill each remaining strip with the early marks of the next desk, taken in reverse order.

All repeats are across desks, and the two one-based ranks of any repeated pair add to exactly r+1. Therefore none can coexist under the cap. This last rank-sum statement is specific to the displayed construction. Other minimal layouts need not reuse marks in precisely that way.

## What the desk could and could not guarantee

In the four-desk example the program checked 715 allocations of zero through nine copies. None repeated a mark. It also checked all 282 count patterns with ten copies and no more than nine at any desk. Exactly 22 collided, and 260 did not. The ten-at-one-desk inputs are outside the individual nine-slot tables and the program rejects them separately. These counts refer to allocations, without weighting by order or demand.

The redesigned marks cannot enforce a global cap or establish complete reporting. A local counter reset can reissue a mark after only two total quotes. The mark bound is conditional on stable local history and the global premise.

## Try it in a terminal

The issue command uses zero-based office IDs and one-based positions. The merge command takes p counts in office order. The restart demonstration deliberately loses its memory.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/branches.rs -o "$scratch/branches"
printf 'issue 4 9 0 9\nissue 4 9 1 1\nmerge 4 9 9 1 0 0\nmerge 4 9 3 3 2 2\nrestart 4 9 0\n' | "$scratch/branches"
~~~

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

Is 22 the smallest number of overrun patterns that must collide with only 17 marks? A shop that wants to avoid accidental reuse and a shop using collisions as alarms have very different incentives. Who establishes the cap while the offices are apart?
