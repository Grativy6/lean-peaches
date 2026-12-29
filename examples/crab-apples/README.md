# Crab Apples · Try a question with two readers

[Open offline](index.html) · [Browse by depth](INDEX.md) · [Proof baskets](../../peachedex/guide/BASKETS.md) · [Evidence map](MAP.md) · [Check all 128](check.py)

**What could two agreeing readers still miss?** Choose a small counterexample before trying a whole study.

| Start here | Your move | What to watch |
| --- | --- | --- |
| [Thirty Chords · #036](forward/chords/README.md) | [Flip the golden ratio](forward/chords/index.html) | Can you have the right number of lines of the right length and still draw the wrong edges? |
| [44 for the wrong reason · #110](../../peachedex/guide/110.md) | [Try 10 zeros and seven digits](A/index.html) | Choose the label that has no parent in the deeper reading. |
| [Nine surprises · #116](B/DISKS.md) | [Check the two input lists](B/verify_keys.py) | Every membership decision is unchanged. Eight assignments are repeated. |
| [A permanent reader · #068](forward/strip.md) | [Compare the rows](forward/results/068.tsv) | A different legal route saves seventeen slots for one pair of labels. |

## Read offline

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open **`examples/crab-apples/index.html`**. The guide draws on all 278 studies. For any of the 128 additions, choose **Try a saved case**. Pick a row and type a prediction or change one number. The browser compares against the stored reply. The next section reruns the original programs.

## Replay

Use a Linux checkout with Python 3.12 and rustc 1.99.1 or a compatible toolchain. No third-party Python packages, Cargo downloads or proof tools are needed for the numerical readers. Keep Python assertions enabled. From the repository root, run whichever checks you want.

~~~sh
python3 -B examples/crab-apples/check.py 36
python3 -B examples/crab-apples/check.py 34 68 110 116
python3 -B examples/crab-apples/check.py --records
python3 -B examples/crab-apples/check.py
~~~

The third command checks the saved sources, inputs, study associations, cards and tables without a compiler. The last one recompiles the Rust comparisons with optimization levels 0 and 3 and checked arithmetic, runs both input orders, compares every response to Python and locates one altered answer per study. [Run record](checks/replay.txt). To verify the old guide page identities too, add `--history` in a Git clone containing [the earlier edition](https://github.com/Grativy6/lean-peaches/commit/1b20b6c61a1fc8a64895772c38127fe46f348c95).

[Thirty Chords has a separate formal replay](forward/chords/MAP.md). It uses Lean, Mathlib and Rocq. The 128 numerical calculations do not require these installations.

## Whose comparison is this?

Christopher D. Pang asked for a portable test for every entry and directed the three rooms. Hearthline in [Room A](A/README.md), [Room B](B/README.md) and [the forward room](forward/README.md) made the experiments and readers. The original studies keep their own credits and conditions. [The supplied six-color witness](forward/CREDIT.md) has its own attribution and license.

## Unresolved

A matching pair of programs can share the wrong inputs. The experiment cards identify those inputs and give a control to challenge a result. The original proofs cover their own hypotheses.
