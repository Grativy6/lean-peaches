# Decision baskets · reading and replay map

**[All 109 forward baskets](../../peachedex/guide/BASKETS.md)** · [B45 and later](../../peachedex/guide/214.md) · [Sunflower geometry](../../peachedex/guide/238.md) · [Sunflowers and shells](gold-window/README.md) · [Evidence](../pairs/MAP.md)

The reader and inventory below preserve the first 44 decision studies. The complete guide also covers the later comparisons.

[Start with a question](README.md) · [Search offline](index.html) · [Machine index](guide.json) · [Peachédex](../../peachedex/README.md)

## Human notes

26 December 2026 · Christopher D. Pang with Hearthline. Chris asked for the studies, proofs, offline experiments and readers to travel together. The sample transactions are fictional. The reader chooses the inputs and decides whether the model is appropriate. Use only data you mean to disclose. The offline pages run local calculations. Opening one does not run a proof checker.

## The two numbers

B01–B44 are decision baskets [#170](../../peachedex/guide/170.md) through [#213](../../peachedex/guide/213.md). Each has a study, experiment and source map. Search for B43, #212, invoice or a qualified name like `RunNames.PairCostLaw`. In the original seven kits three modules define DeskLaw. Across the 44, twelve do. A thirteenth study discusses the label. The selected module and source revision matter.

Two studies at the pie fair share the same method. [One Mistake, Two Covers](../bell-at-the-fair/two-covers/MAP.md) contributes 15 further shared statements. [The third photograph](../bell-at-the-fair/three-covers/MAP.md) adds 12. The complete release adds 549 module-qualified law statements, including the 522 under B numbers. There is no second count for the same dependency copied into another kit.

## Check one study

Download the [full repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip) and extract it. From the root, use Python 3.11 or newer. The directory builder and checksum check require only the standard library.

~~~sh
python3 -B examples/baskets/build.py
python3 -B examples/baskets/build.py --kit 43 --out review-43.zip
cd examples/baskets/same-score
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B certify.py --sheets blue.tsv gold.tsv --caps 1 1 --order 4,5,1,2,3,6 --compare examples/demo
~~~

For a standalone ZIP, use a new output path, then extract the kit and open its index.html. Full replay requires the versions named in the study, including Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with its standard library and rocqchk. Rust studies use rustc. B01’s executable comparison also uses Node. Read the selected study for its commands. A failed tool invocation earns no verdict.

## Where to look

| Question | Evidence |
| --- | --- |
| Which theorem? | [guide.json](guide.json) lists the original module, law name, declaration, pinned revision and line numbers for Lean, Rocq and the common term. Paths begin at the study folder, whose path is relative to examples. |
| Do both sides address the same question? | Compare common/*.terms with the two source files. Check the primitive vocabulary, variable ranges and assumptions. Matching bodies alone cannot establish semantic equivalence. |
| What was replayed? | Each study’s results/Verification.txt records the formal run. Both Lean readers see one export. Rocq checks a separately written proof. Each study’s MAP.md explains the scope of its implementation tests and altered inputs. |
| Which version? | Each folder has a SHA256SUMS.txt over its public files. The older guide JSON records source package digests from before documentation was adapted for this collection. Use the current file list for this edition. |
| How can I trace a source across kits? | [The register exercise](one-name/README.md) reconstructs the first seven kits. [Guide 07](decisions-guide.md) checks seven examples on an invoice. [Guide 08](histories-r2-guide.md) checks six review histories and carries the corrected direct request reader. |
| What does each language check? | [Growing a PEAR](../bell-at-the-fair/two-covers/PEAR.md) describes how to write and challenge the common promise. Neither language authenticates the sample events. |

## Reproduce this edition

The [Peachédex catalog](../../peachedex/catalog.json) owns the accession numbers, questions and evidence anchors. [build.py](build.py) reads it and the studies themselves to generate README.md, guide.json and guide.js. The last file lets the [browser](browse.js) work without a server. Use `--write` after an intentional source update. Run without arguments to catch drift.

[Release checks](release-checks.json) summarize this edition’s local replays. The 46 formal logs were compared with the included proof records. The executable checks, separate reader comparisons and browser exercises have narrower finite coverage. They do not imply that two reports describe independent events or that every possible input was tested.

## Unresolved

A choice about which evidence to trust can change a verdict even when the mathematical model and every proof stay fixed. Record the source of that choice with the review.
