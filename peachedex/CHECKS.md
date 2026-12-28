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

## What happened on the prepared source edition?

- The guide retains all 213 previous entries and their 574 connections. The new edition has 278 questions, 47 families, 12 walks and 657 connections. The earlier decision browser still reproduces its 44 entries and 522 laws. Its builder checks the full numbered sequence before rendering that smaller edition.
- In an offline browser the test opened every basket, followed every declaration selector, opened the 65 new experiments and exercised the search and reading paths at six widths from 320 to 1,280 pixels.
- Both readers reproduced [3,949 answers](../examples/pairs/answers.tsv). Among 1,838 short names, 640 have more than one possible source. There are 2,696 paired rows with shared expressions and 1,253 with matching names that require separate statement inspection.
- All 126 earlier kits passed restoration and statement checks. The 101 forward kits through B101 passed their contract checks. The three closing suites passed their source checks.
- The 181 additional numerical comparisons were run from the assembled sources. These include 44 related experiments, ten shared kits for #152–169, 119 comparisons for B01–B101 and eight for B102–B109. Two runs deliberately reproduce differences. See [the build test](guide/249.md#inside-the-basket) and [the changed counts](guide/263.md#inside-the-basket). A stored digest depends on its precise comparison question.
- I reran both proof languages on [Two trails](../examples/pairs/first/two-trails/README.md), [Width guard](../examples/pairs/first/room-b/radix/README.md), [Three corners](../examples/pairs/earlier/corners/README.md), [One rule short](../examples/baskets/one-rule-short/MAP.md), [One bend](../examples/baskets/one-bend/MAP.md) and [the three closing suites](../examples/baskets/gold-window/MAP.md). Other entries link to the earlier proof records. These are selected fresh kernel runs.
- The first clean replay exposed a missing shared [stream reader](../examples/baskets/one-reminder/stream.py) and two omitted [Order](../examples/pairs/experiments/after-sheet/lean/Order.lean) [sources](../examples/pairs/experiments/after-sheet/rocq/Order.v). The affected checks passed after the original files were included. Imported proofs, logs and templates retain their original whitespace where needed for byte comparisons. Two printable examples had links to local files. The public copies point to the corresponding examples in this repository and render identically.

### A quick challenge

Look up `price_law` in **Baskets**. There are 48 matches. Hide the module on one result, then choose another. Six additional bits suffice for a fixed-width identifier within that short-name group. Dropping more of the context can change the price.

Try **Structural** and **Numerical tests** separately in the collection. Each filters to 150 entries in this edition. Selecting both leaves 84. Equal counts alone cannot identify the selected studies.

## Unresolved

Two successful proof checks do not certify translation between languages. The programs can share the wrong selection, observations or definitions. A check against a stored artifact cannot identify an unrecorded execution. Each study’s claim, assumptions and counterexamples should be inspected together.
