# Replaying the two rooms

[Start](README.md) · [Study map](MAP.md) · [Reader](BOARDS.md) · [File hashes](sources.json)

This chapter collects the two rooms’ 14–15 December 2026 calculations in one versioned environment. The lab runs used Lean 4.33.1 and Mathlib at [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The second replay used Lean4Lean at [67f63b0](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3). The [chapter lockfile](../lake-manifest.json) and [toolchain](../lean-toolchain) differ from the repository’s main ones.

## What ran for this edition

On 15 December 2026 all 194 selected modules compiled. Both Leanchecker and Lean4Lean replayed every selected name. The second checker reported 3,400 declarations across ten groups, including definitions and generated declarations. The proof count is a module inventory. The written derivations have their own limits.

All eleven finite tables were read with the Rust tool. Across the 44 questions all 1,826 answers decoded to the supplied values. The exported shelf reached the optional CLEAN reader with every question and source hash intact. The HTML checks opened 19 pages offline at both widths. The two controlled examples checked a hidden stop at 54 versus 55 and a ripple with six versus five samples.

## What to check

| Question | Where the evidence ends |
|---|---|
| Can every sample be positive with a hidden stop? | [A’s derivation](a/derivation.md) and [the strict budget theorem](a/BudgetTest.lean) assume a bound on angular variation and a specified error law. |
| Is the fastest set a circle? | [A’s construction](a/roundness/derivation.md) has a broad class of speed profiles. The rival profiles need not satisfy the fluid equations. |
| How expensive is one layout that answers both rooms? | [The combined result](shared/README.md) separates the Lean construction below 54.5464 from a much narrower interval obtained by a written reduction and rational arithmetic. |
| What happens between measurements? | [B’s index](b/README.md) links the observation rules, physical assumptions, exact inequalities, numerical comparisons and open edges. A replay checks the statements in the linked Lean files. |
| Does 750,000 versus 1,875,000 settle the minimum? | [The width calculation](b/energy-width/MAP.md) includes conditional Lean steps and written estimates with numerical controls. The minimum remains open. |
| How much information must travel? | [The finite boards](BOARDS.md) compare answers on the declared states. The [original counting argument](b/hidden-lines/bound.md) has further hand steps beyond its finite Lean graph estimate. |

An evidence page describing the original runs records what was checked at the time. Links here lead to the public replay and the supporting calculations. The private transcripts, personal materials and local build wrappers remain outside this edition. The public replay, source index and test code let another reader generate fresh results.

## Lean

Use Python 3.11 or newer. From this folder, inspect the source index before installing any packages.

~~~sh
python3 -B replay.py --list
python3 -B replay.py --list JointAudit
~~~

Prepare the parent point-and-ring Lake environment using its [installation instructions](../README.md). If dependencies are already available, reuse them. With the chapter tools installed, run one proof with its imports or the full set.

~~~sh
python3 -B replay.py Net
python3 -B replay.py AllPeaks
python3 -B replay.py Reader
python3 -B replay.py JointAudit
python3 -B replay.py
~~~

`Reader` here means [B’s shared-pressure reader](b/shared-pressure/Reader.lean). The older [single-swirl reader](../Reader.lean) belongs to the parent replay. Those two files have different meanings. The runner lists the six shared modules explicitly to keep the two readers separate.

The full command compiles **194 modules** in a temporary directory, with warnings as errors, then replays groups of at most 20 with Leanchecker. Set the optional `LEAN4LEAN` environment variable to the absolute path of the compatible independent executable to repeat each group through that checker. The runner checks the exact replay roster. It verifies the 135 original source hashes even for a selected proof. If you edit one, the recorded source comparison will fail. Keep your edited edition distinct.

## Direct controls

Run from this folder with assertions enabled. The independent examples are separate programs. Some sweeps and exact rational enclosures can take substantial time.

~~~sh
python3 -B b/check.py
python3 -B a/bracket/triad.py --aligned
python3 -B a/roundness/net.py
python3 -B shared/joint_price.py
python3 -B b/one-total/check.py
python3 -B b/hidden-lines/readback.py
python3 -B b/visit-limits/examples.py
~~~

The angular and clock programs use the Python standard library. [The direct quadrature comparison](b/energy-width/direct.py) additionally uses NumPy. It is a numerical control. Its [premium intervals](b/energy-width/premiums.dat) come from [limits.py](b/energy-width/limits.py). [panels.dat](b/energy-cost/panels.dat) keeps just the 19 pairs of endpoints from [joint.py](b/energy-cost/joint.py) for the independent energy comparisons. No raw execution log is an input.

Four additional Rust programs use the standard library and can each be compiled separately with `rustc --edition=2021 -O`. They check [rosters](b/scope-change/rosters.rs), [per-turn exclusions](b/by-turn/joint.rs), [visit schedules](b/visit-switch/panels.rs) and [a floating-point recurrence](b/energy-width/tail.rs). The floating-point tail is not used as an interval proof.

## Browser

The HTML files run locally without a server. The optional [browser check](browser-check.cjs) uses Node, Playwright and Chromium. Run `node browser-check.cjs` with Playwright available, optionally pointing `BROWSER_EXE` at a Chrome or Chromium executable. It opens all 19 experiments offline at 320 and 1,000 pixels, exercises controls and checks the two opening transitions. This checks rendering and interaction. The numerical and formal checks are separate.
