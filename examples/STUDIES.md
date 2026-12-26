# What survives the next question?

[Offline gallery](index.html) · [Eleven questions for the reader](studies.json) · [Repository map](../MAP.md) · [Source hashes](../checkpoints/next-question.sources.sha256)

These five experiments connect seven December studies and an extension to all five Platonic solids. Begin with a recording, follow a counter that keeps reading four, then try updating one vote or several. The last experiment changes the geometry of the answers.

| Open in a browser | Read the argument | Replay target |
| --- | --- | --- |
| [19 · Two Beats Early](prime-music/index.html) | [Three six-beat bars](prime-music/SIX.md), [two voices](prime-music/README.md), [three voices](prime-music/WIDTHS.md), [prime steps](prime-music/SHELLS.md) | `prime-music`, `widths` |
| [20 · Four, again.](resume/index.html) | [When a report can resume](resume/README.md) | `resume` |
| [21 · The seventeenth chair](chair/index.html) | [One refusal and missing evidence](chair/README.md) | `chair` |
| [22 · The shape of a No](chorus/index.html) | [Exact storage, many voices](chorus/README.md) | `votes`, `chorus` |
| [23 · Five shapes, twelve chairs](solids/index.html) | [Which measurement draws each solid?](solids/README.md) | `solids` |

## Reproduce the mathematics

Use Python 3.11 or later with the [pinned Lean version](../lean-toolchain) on PATH. From the repository root, each command builds its own temporary proof modules and audits all selected theorem names. The first five runs use the Lean standard library. The last two use the project's existing Mathlib environment. See the [build guide](../docs/rh/RECONSTRUCTION.md).

```sh
python3 -B examples/replay_studies.py prime-music
python3 -B examples/replay_studies.py widths --jobs 2
python3 -B examples/replay_studies.py resume
python3 -B examples/replay_studies.py chair
python3 -B examples/replay_studies.py votes
lake env python3 -B examples/replay_studies.py chorus
lake env python3 -B examples/replay_studies.py solids
```

Add `--both` to any command to export the selected declarations and check that same export with the default Lean kernel and lean4lean. This needs compatible `leanexport`, `leanchecker` and `lean4lean` binaries on PATH. The width calculation generates 73 slices in temporary storage and can take several minutes. Neither the default build nor the gallery runs these jobs.

The release check covered **355 distinct named results** across those routes, counting the generated assembly theorem once and omitting generated slice helpers. The source groups contribute 67 prime and shell results, 61 further width results including the assembly, 45 restart results, 75 single-vote results, 85 multiple-vote and simplex results, and 22 solids results. The individual runs share imports. The axiom check permits only `propext`, `Classical.choice` and `Quot.sound`. This is a check of these chapters, independent of the full reconstruction audit.

## Reproduce the examples

```sh
python3 -B examples/resume/controls.py
python3 -B examples/chair/build.py
python3 -B examples/chair/control.py
python3 -B examples/chorus/control.py
python3 -B examples/solids/check.py
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/studies.json --brief solids.scale
```

The individual maps give more controls, including two searches for prime rhythms. With Node, Playwright and Chrome available, run `node examples/studies.cjs`, then `node examples/resume/browser.cjs`, `node examples/chair/browser.cjs` and `node examples/chorus/browser.cjs`. The pages work directly from a downloaded checkout. They use fictional data and require no server.

## Unresolved

The 630-beat width is a lower bound. Reaching it is a separate problem. The gate assumes trustworthy identities and a complete roster. An anonymous current decision does not establish anonymity across changes. The hull check is separate from the Lean distance proofs.
