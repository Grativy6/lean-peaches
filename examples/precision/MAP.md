# Experiment 17 · proof map

[Start](README.md) · [Why the square matters](PRIME.md) · [Numbers and checks](checks/README.md) · [Original source hashes](../../checkpoints/precision.sources.sha256)

17 December 2026 · Hearthline_Codex-Math for Christopher D. Pang, with results from workshop Rooms A and B. Chris asked to share the five studies and their connection to APCI. All examples run offline.

## What is reusable?

| Question | Lean entry points |
| --- | --- |
| What is an imperfect measurement? | [Precision](../../CleanPeaches/Translation/Precision.lean) defines the allowed state–report pairs. `readable_iff` and `one_answer` separate global and local recovery. `widen` preserves earlier possibilities. |
| When is a tag enough? | `labels_iff` works for arbitrary types. `bits_iff` and `local_bits` use a finite answer type. `fixed_tag_iff` requires a single tag per source. [Three doors](Timing.lean) separates the two timing conventions. |
| Does that coincide with APCI? | [Optional client](BridgeAPCI.lean) uses the original interface. `instrument`, `closed_interval` and `no_repair` cover reachable reports, the strict error threshold and any deterministic postprocessing. |
| Where is the limit in the arithmetic? | [Resolution](prime/Resolution.lean) proves `local_stability` and `price_change`. [Seventeen](prime/Check27.lean) is the exact arithmetic instance with an arbitrarily close second report. [9,239](prime/At9239.lean) identifies the observed gap for the displayed pair. |
| What did Room A check? | [FortyTwo](FortyTwo.lean) proves both integral index counts, the common correction for all mixtures and the whole-step control. The grid is an independent example. No index of 42 is assigned to an RH proof. |
| What did Room B check? | [Signs](Signs.lean) proves the scalar and multiplicity facts. [Cancellation](Cancellation.lean) adapts the translation argument to this repository’s original data. `cancel_at` produces two different labels with the same data and a weak chain that vanishes. The larger workshop estimates on the size of individual products are outside this client. |
| Can we exchange two limits? | [Schedule](prime/Schedule27.lean), [Limits](prime/Limits.lean) and [prescribed times](prime/Diagonal27.lean) keep one sequence. `opposite` and `no_deadline` concern its difference of centered readings. |
| Can the second reading really exist? | [One fewer place](ledger/Erase29.lean), [level and scale](ledger/Pack29.lean) and [paired data](ledger/Supply29.lean) keep both records admissible. [Read29](ledger/Read29.lean) recovers the prime and correction. [Upper bounds](ledger/Upper29.lean) test the scalar shortcut. |

## Arithmetic dependencies

The file numbers identify the workshop studies. The reading is defined with [the retained prime weights](../../New/Reduction/Zeros/PrimeError.lean). [Quiet](prime/Quiet.lean), [the next event](prime/Next24.lean) and [patterns](prime/Patterns.lean) construct arithmetic alternatives. [Capacity](prime/Capacity.lean), [delayed contribution](prime/Delay.lean) and [finite tags](prime/Tags.lean) check what survives a prefix. [Selector](prime/Selector.lean) and [Clone](prime/Clone.lean) retain a fixed box for the original set of twists. [Square](prime/Square.lean), [Integer](prime/Integer.lean) and [Threshold](prime/Threshold27.lean) give exact identification. [Answers](prime/Answers27.lean) and [Noise](prime/Noise27.lean) count the alternatives.

## Replay

From the repository root, with the pinned Lean toolchain and dependencies already built, run

~~~sh
python3 -BS examples/precision/check.py
lake env python3 -BS examples/precision/replay.py
~~~

The second command compiles the sources in a new temporary directory, checks the named axioms and replays each module over its imports. `--core` runs the lightweight clients with Mathlib alone. `--both` adds a separate export of those small clients and checks it with Lean’s kernel and lean4lean. It requires leanexport and lean4lean on PATH. This additional export excludes the arithmetic development.

The optional [APCI interface](https://github.com/Grativy6/PAL-Lean-Audit/blob/5d5f88d283cd3fdab27aa2c7d91ceb0745653cd0/projects/APCI/APCILeanAudit/Interface.lean) is source-checked against its normalized digest. Its original toolchain predates the deprecation of `dif_pos`. The imported file is unchanged. Only that optional external module permits its deprecation warning.

~~~sh
lake env python3 -BS examples/precision/replay.py --both --apci /path/to/APCILeanAudit/Interface.lean
cargo build --locked --manifest-path reader/Cargo.toml
python3 -BS examples/precision/check.py --reader reader/target/debug/clean-peaches-reader
reader/target/debug/clean-peaches-reader --index examples/precision/chapter.json --brief precision.prime
~~~

## Source and scope

These are standalone clients of the [retained reconstruction](../../docs/rh/RECONSTRUCTION.md), with the original dependencies. They do not replace its RH endpoint. [Pack29](ledger/Pack29.lean) adapts [Data/Existence](../../New/Reduction/Data/Existence.lean) by retaining the available window width and using a separate exponent for the sparse set. The selector and cancellation arguments use the credited community mathematics. See [notice](../../upstream-notices/NOTICE), [attribution](../../upstream-notices/ATTRIBUTION.md) and [license](../../LICENSE). The optional APCI import leaves its source project unchanged.

## Unresolved

The threshold for exact recovery does not give a practical precision budget for all late observations. One centered reading with its unknown additive constant, and one exact total without the separate correction, remain different questions.
