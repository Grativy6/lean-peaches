# OpenAI Math research map

[Overview](README.md) · [Repository map](../MAP.md) · [Source manifest](../checkpoints/two-layers.sources.sha256)

## Human notes

15 December 2026 · Chris Pang asked to build a dedicated place for work from OpenAI’s math collection. Hearthline prepared the first chapter. The pinned manuscript remains upstream. This folder contains the independent extension.

## Spectral height · Family 385

| Question | Upstream | Lean PEACHES |
|---|---|---|
| What is one reading? | [Lattice, rows and pivots](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L736-L807) | [One layer](../examples/spectral/README.md) · [First sign at 2](spectral-height/AtTwo.lean) |
| What can splitting the tests cost? | [Contact](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L898-L916) · [Partition bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1098-L1118) | [Overlap and sharp examples](spectral-height/README.md#what-exactly-is-sharp) |
| Which layer can hide a distinction? | [Algebraic lifts](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L922-L936) | [Two-layer calculation](spectral-height/DoubleContact.lean) · [Change one count](spectral-height/index.html) |
| What can I verify locally? | [Source hashes](spectral-height/source.json) | [Replay](spectral-height/replay.py) · [Arithmetic](spectral-height/check_layers.py) · [Three lookups](spectral-height/questions.json) |

The chapter began from [OpenAI’s December 14 edition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/README.md). The example at 17 is our application of the local framework. The Lean modules assume the stated evaluation properties. The written argument identifies those properties in the source.

## Unresolved

The reader’s question fixes the scope of the answer. The worst-case spread with two layers does not settle every higher-order profile.
