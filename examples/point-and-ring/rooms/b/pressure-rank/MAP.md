# What a fixed number of widths buys · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[OrderedSpeed](OrderedSpeed.lean) · [PressureBand](../../../total/PressureBand.lean) · [RadialSpan](../../../total/RadialSpan.lean) · [WidthDecay](../../../total/WidthDecay.lean)

**Checks and data**　[check.py](check.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence

| Source | Scope |
|---|---|
| [RadialSpan](../../../total/RadialSpan.lean) | `envelope`, `shift_le`, `radial` handle any finite family with continuous representatives, integrable products and the required shifts. Zero and repeated directions are allowed. |
| [WidthDecay](../../../total/WidthDecay.lean) | `profile` applies the theorem to the board’s exponentials. `contract` checks pressure decay for arbitrary signed coefficients. |
| [PressureBand](../../../total/PressureBand.lean) | `residual_count`, `speed_error`, `pressure_band`, `nine` establish the width-dependent noisy test and use [Work's actual band](../../../total/BandMargin.lean). |
| [OrderedSpeed](OrderedSpeed.lean) | `monotone_error`, `monotone_band`, `nonnegative_family` provide the separate shape criterion. |
| [Checked build](../../EVIDENCE.md) · additional client | Leanchecker and Lean4Lean replayed the first 29 modules and then the additional shape client against the same sources. The logs include source hashes, the compiler version and named axiom reports. |
| [Rational controls](check.py) · [results](../../EVIDENCE.md) | 35 exact Gram calculations with a separate inverse, 16 pressure derivatives, six width counts, and three scales at four widths. The polynomial construction and its unbounded-distance argument are by hand. |
