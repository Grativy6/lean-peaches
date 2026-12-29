# Inside a basket

[Browse by question](../../peachedex/guide/DEPTH.md) · [All 278 entries](../../peachedex/guide/INDEX.md) · [Compare the names](../../peachedex/guide/BASKETS.md) · [Checks](MAP.md)

**Suppose someone says “I checked `price_law`.” Which proof did they read?** The short name occurs on 48 different rows. A module name resolves the ambiguity in this edition. Without it, a fixed-width label for those 48 choices needs six bits. Five bits name only 32.

Open [#001](../../peachedex/guide/001.md) for a copied test, [#249](../../peachedex/guide/249.md) for a reader that silently changed identity or [#277](../../peachedex/guide/277.md) for two radii with the same directions. In the offline guide open **Basket**, then try hiding a module name. Choose a different result and compare its sources.

| In the basket | What you can check |
| --- | --- |
| 🍑 Peach · Lean | Find the named declaration and inspect its assumptions. |
| 🍐 Pear · Rocq | Read the corresponding statement. Compare both vocabularies, quantifiers, types and domains. |
| 🦀🍎 Crab Apples · Python and Rust | Two programs independently locate the statements and count what remains identifiable when a name is shortened. Each study also links to a [numerical comparison](../crab-apples/INDEX.md) with its own inputs, results and limits. |

[Thirty Chords](../crab-apples/forward/chords/README.md) gives a worked example. Compare [five Lean and Rocq pairs](../../peachedex/guide/lemmas/thirty.md) with the [25 numerical cases](../crab-apples/forward/results/036.tsv). The name check below can locate each proof. The numerical experiment can expose a prediction that fails on particular inputs.

## Repeat the name experiment

From the repository root with Python 3.11+ and a Rust 2021 compiler, run the following command. It uses only the standard libraries and temporary build directories.

~~~sh
python3 -B examples/pairs/check.py
~~~

[Python](check.py) groups declarations by short name. [Rust](reader.rs) sorts them and measures adjacent runs. They inspect each named line, compare the text of common expressions when available, and compute the smallest width that distinguishes the addresses left by a short name. They must reproduce the exact [answers](answers.tsv) in both input orders and at two optimization levels. They also reject a crossed source pair, a shifted line, a changed statement reference and a duplicate.

The two readers share the [list of addresses](laws.tsv), file bytes and naming convention. They can agree on the wrong selection. A checker of the text cannot establish that Lean and Rocq interpret it alike. A successful calculation about a proof address also cannot certify the underlying mathematical statement.

## Three ways to go further

- [Rebuild the first 151](first/README.md). One entry can share a kit with other questions. The additional #001 experiment has its own scope.
- [Read the earlier selections](earlier/README.md). Look for the named clients that connect the original statements to the paired files.
- [Explore the later experiments](../baskets/README.md) or [open the eight closing studies](../baskets/gold-window/README.md). The comparison question may be narrower than the main theorem. The guide keeps those two questions visible together.

## Unresolved

Could two readers agree about the same name and still be checking different definitions? Pick a primitive in the vocabulary, change its meaning on paper and predict the first declaration affected.
