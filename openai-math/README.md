# Working from OpenAI Math

[Lean PEACHES](../README.md) · [Map](MAP.md) · [Upstream collection](https://github.com/openai/math) · [Source history](https://github.com/openai/math/blob/main/history.md)

This is an independent research folder in Lean PEACHES. Each chapter starts at a particular edition of an OpenAI manuscript. We keep a link and hashes for the source, then build our own examples and checks here. The folder has its own Lean environment with Mathlib as the only direct dependency. No upstream clone is needed.

## Start with 17

[**When the sixth layer speaks**](spectral-height/README.md) · [Single HTML experiment](spectral-height/index.html) · [Original paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf#page=12)

Two lists have identical scores every time a whole slot is left out. What if the reader can keep five of the six layers?

1. Open the [offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip) after extraction and choose experiment 12 in `examples/index.html`. You can also save just the experiment HTML.
2. Start at **221**. Switch between the two examples without changing the selected layers.
3. Choose **Read all six**. Every smaller group agreed in the second example. The complete scores are 76 and 75.

The part taken from the manuscript is a way to charge for omitted tests, in §2.2, equation (2.7). Our extension compares overlapping groups and gives sharp examples of lost local information. The distinction concerns the records a reader keeps. The manuscript’s global height bound is unchanged.

## Locate the source

Run these commands from the root of Lean PEACHES. The first shows where to look. The second is optional if you have the [PDF](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) or [TeX file](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex). Supply either path or both.

~~~sh
python3 -B openai-math/check_source.py spectral-height
python3 -B openai-math/check_source.py spectral-height /path/to/paper.pdf /path/to/main.tex
~~~

The reader compares the exact bytes with the [edition record](spectral-height/source.json) and exits nonzero on a missing or different file. A line-ending change counts as a byte change. The reader uses Python’s standard library and has no network calls. No manuscript files are vendored here. [Upstream license](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE).

## Replay with Mathlib

The [first arithmetic check](../examples/spectral/check.py) and [two-layer check](spectral-height/check_layers.py) use Python 3.10 or newer. The second runs through the full three-slot tables, a set of larger examples and the root congruences used in the proof.

~~~sh
python3 -B examples/spectral/check.py
python3 -B openai-math/spectral-height/check_layers.py
~~~

For the Lean modules, use Lean and Lake with the [toolchain](lean-toolchain) and [lockfile](lake-manifest.json) in this directory. On a first install, dependency setup and the Mathlib cache may need network access and disk space.

~~~sh
cd openai-math
lake exe cache get Mathlib.Tactic
python3 -B spectral-height/replay.py
~~~

The replay uses a temporary object directory. It compiles the original [one-layer algebra](../examples/spectral/Contact.lean) and [axiom audit](../examples/spectral/Audit.lean), the [prime 2 case](spectral-height/AtTwo.lean) and the [new two-layer algebra](spectral-height/DoubleContact.lean). It then runs Leanchecker on all four modules. The application to the period ring and the number field is a [written proof](spectral-height/README.md#one-unit-when-only-one-layer-is-absent). The upstream paper has not been formalized by this replay.

## Bring one answer back

The [three-question index](spectral-height/questions.json) includes the original source edition, assumptions, conclusion, limit and kind of evidence. From the repository root, with the [optional Rust reader](../WORKSHOP.md), export the two different questions together.

~~~sh
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index openai-math/spectral-height/questions.json --shelf layers.whole layers.last > layers.json
~~~

[CLEAN PEACHES](https://github.com/Grativy6/clean-peaches/blob/main/pilots/math-shelf/README.md) opens that selection in a terminal or an MCP host. Request `layers.original` to see where the first attempt broke. Reading a result does not run the proof.

## Unresolved

What changes at three layers when the earlier generator is no longer a multiple of the prime in the full later quotient?
