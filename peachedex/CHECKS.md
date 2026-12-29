# What was checked in this edition?

[Peachédex](README.md) · [Statement and kit index](guide/BASKETS.md) · [Inside a basket](../examples/pairs/README.md) · [Replays](../examples/pairs/MAP.md)

## Human notes

Christopher D. Pang requested the public edition. Hearthline assembled and checked it on 28 December 2026. These checks cover the guide and the new companions. The proof programs and earlier checks keep their separate scopes. The ordinary RH reconstruction was unchanged.

## Reproduce the short checks

Use the repository root with Python 3.11 or later. The third command compiles a standard-library Rust 2021 reader. The other checks need only Python. Keep assertions enabled.

~~~sh
python3 -B peachedex/verify.py
python3 -B examples/baskets/build.py
python3 -B examples/pairs/check.py
python3 -B examples/pairs/first/restore.py
~~~

| Check | Scope |
| --- | --- |
| [Guide](verify.py) | Regenerates the views in memory, checks the numbered entries, proof and companion paths, scope of the recorded proof graph and stored comparison cards. |
| [Python](../examples/pairs/check.py) and [Rust](../examples/pairs/reader.rs) | Check the declared locations and count the possible sources left by each short name, using two approaches. The [stored run](../examples/pairs/checks.txt) includes four altered inputs, two orders and two optimization levels. |
| [Restorer](../examples/pairs/first/restore.py) | Restores shared imports for 126 earlier kits and checks the statement contracts. Add the kit name and `--prove` to run the proof tools. |

## All 278 studies have numerical experiments

- The [numerical guide](../examples/crab-apples/INDEX.md) has 348 links to 309 distinct experiments. The 128 new tables complete the 150 previously served questions. Together the records contain 307 agreements and the two earlier disagreements.
- [The new replay](../examples/crab-apples/checks/replay.txt) compares 243,970 rows in both orders with two Rust builds and Python. It also checks an altered answer in each table. Run `python3 -B examples/crab-apples/check.py` from the repository root. [Commands and versions](../examples/crab-apples/README.md#replay).
- [Thirty Chords](../examples/crab-apples/forward/chords/MAP.md) adds five Lean and Rocq pairs at #036. Both proof systems checked the five-class model. The [coordinate argument](../examples/crab-apples/forward/chords/README.md) is written out separately. The numerical readers cover 25 settings.
- The address check now covers [3,954 pairs](../examples/pairs/answers.tsv) in 239 kits. There are 1,843 short names and 640 ambiguous ones. Of the pairs, 2,696 share an expression and 1,258 are linked by name.
- The guide rechecks all stored routes and results. The earlier 181 experiments and earlier proofs retain their own run records. The new numerical comparisons and the #036 addition have fresh runs.

## Earlier checks on [the 278-study edition](https://github.com/Grativy6/lean-peaches/pull/71)

- The guide retains all 213 previous entries and their 574 connections. The new edition has 278 questions, 47 families, 12 walks and 657 connections. The earlier decision browser still reproduces its 44 entries and 522 laws. Its builder checks the full numbered sequence before rendering that smaller edition.
- In an offline browser the test opened every basket, followed every declaration selector, opened the 65 new experiments and exercised the search and reading paths at six widths from 320 to 1,280 pixels.
- Both readers reproduced [3,949 answers](https://github.com/Grativy6/lean-peaches/blob/1b20b6c61a1fc8a64895772c38127fe46f348c95/examples/pairs/answers.tsv). Among 1,838 short names, 640 have more than one possible source. There are 2,696 paired rows with shared expressions and 1,253 with matching names that require separate statement inspection.
- All 126 earlier kits passed restoration and statement checks. The 101 forward kits through B101 passed their contract checks. The three closing suites passed their source checks.
- The 181 additional numerical comparisons were run from the assembled sources. These include 44 related experiments, ten shared kits for #152–169, 119 comparisons for B01–B101 and eight for B102–B109. Two runs deliberately reproduce differences. See [the build test](guide/249.md#inside-the-basket) and [the changed counts](guide/263.md#inside-the-basket). A stored digest depends on its precise comparison question.
- I reran both proof languages on [Two trails](../examples/pairs/first/two-trails/README.md), [Width guard](../examples/pairs/first/room-b/radix/README.md), [Three corners](../examples/pairs/earlier/corners/README.md), [One rule short](../examples/baskets/one-rule-short/MAP.md), [One bend](../examples/baskets/one-bend/MAP.md) and [the three closing suites](../examples/baskets/gold-window/MAP.md). Other entries link to the earlier proof records. These are selected fresh kernel runs.
- The first clean replay exposed a missing shared [stream reader](../examples/baskets/one-reminder/stream.py) and two omitted [Order](../examples/pairs/experiments/after-sheet/lean/Order.lean) [sources](../examples/pairs/experiments/after-sheet/rocq/Order.v). The affected checks passed after the original files were included. Imported proofs, logs and templates retain their original whitespace where needed for byte comparisons. Two printable examples had links to local files. The public copies point to the corresponding examples in this repository and render identically.

## A quick challenge

Look up `price_law` in **Baskets**. There are 48 matches. Hide the module on one result, then choose another. Six additional bits suffice for a fixed-width identifier within that short-name group. Dropping more of the context can change the price.

Try **Structural** and **Earlier experiments** separately in the collection. Each filters to 150 entries in this edition. Selecting both leaves 84. Keep **Structural** and change the evidence to **Saved cases** to find the other 66. Equal counts alone cannot identify the selected studies.

## Unresolved

Two successful proof checks do not certify translation between languages. The programs can share the wrong selection, observations or definitions. A check against a stored artifact cannot identify an unrecorded execution. Each study’s claim, assumptions and counterexamples should be inspected together.
