# Crab Apples · source map

[Reader guide](README.md) · [By depth](INDEX.md) · [Room A](A/MAP.md) · [Room B](B/MAP.md) · [Forward](forward/MAP.md) · [Thirty Chords](forward/chords/MAP.md)

## Human notes

28 December 2026 · Christopher D. Pang requested the 128 new comparisons and Thirty Chords for Lean PEACHES. Hearthline prepared this edition. The result is a companion to the same 278 questions. Thirty Chords is part of #036. The earlier release and its links remain available at [PR #71](https://github.com/Grativy6/lean-peaches/pull/71).

| Source | Newly served entries | New case rows |
| --- | ---: | ---: |
| Room A | 42 | 130,104 |
| Room B | 42 | 61,710 |
| Forward | 44 | 52,156 |
| Total | 128 | 243,970 |

The earlier 181 numerical records already served 150 entries. This edition has 309 distinct numerical experiments, with 348 links to the 278 studies. Two earlier disagreements remain available, [B80](../../peachedex/guide/249.md#inside-the-basket) and [B94](../../peachedex/guide/263.md#inside-the-basket). A separate name comparison covers the paired declarations.

## Inspect a return

1. Select an entry in [the registry](registry.json) by its three-digit number. Its field `stem` names the suite. Within its folder, the files with that stem give the JSON question and the Python and Rust readers.
2. The study card, case table and [example return](forward/returns/036.json) travel with the number. Each case is a space-separated input, one tab and an ordered, space-separated integer answer, ending with LF. Read the study's conventions before interpreting the columns.
3. [check.py](check.py) verifies the control and the SHA-256 of each carried input. The shared runner reads a fixed set of local modules. It never executes a command from the receipt. [Public replay](checks/replay.txt) · [Earlier assembly identities](checks/prepared.json). Inputs, counts and shared assumptions are evidence about particular computations.
4. [The updated study links](../pairs/routes.json) bind the checks to cards. The priorPage field records the PR #71 Markdown bytes. The earlier pages gained new links in this edition. The public replay checks the current question and proof names separately from the optional earlier Git lookup.
5. [The numerical guide builder](../../peachedex/numerical.py) derives its case data from the exact tables and carries the outcomes of the 181 earlier comparisons. The browser verifies the digest before presenting a saved table.

## A control that mattered

A Room B review corrected the width attached to 571 in the 29-key table. All five related results retained the same case bytes. The first joint run was set aside when its source identities changed. The corrected assembly and this portable edition were rerun from the revised sources. [Repeat the input comparison](B/DISKS.md).

## Unresolved

A record authenticates no one by itself. The computational evidence does not certify the translation of a mathematical statement or the full reach of a theorem. Use [the verification guide](../../peachedex/CHECKS.md) to distinguish fresh checks from earlier evidence.
