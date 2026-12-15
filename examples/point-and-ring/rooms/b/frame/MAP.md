# The difference between a shifted instrument and a shifted probe · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Geometry](Geometry.lean) · [Restricted](Restricted.lean) · [Staggered](Staggered.lean) · [TiltPrice](TiltPrice.lean) · [WholeCurve](WholeCurve.lean)

**Checks and data**　[frame.board.json](frame.board.json) · [read_frame.py](read_frame.py) · [tilt.py](tilt.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What was verified

| File | Use |
|---|---|
| [Geometry](Geometry.lean) | `rotated`, `guaranteed`, `opposite`, `relative_fixed` and `relative_readable` express the two coordinate systems. |
| [Restricted](Restricted.lean) | `concealed` proves the sharp cost remains necessary on the residual space with the cosine-four coefficient fixed to zero. This is needed after the two worlds acquire the same apparent cosine term. |
| [TiltPrice](TiltPrice.lean) | `price` covers all finite layouts and positive energy assignments. `identical` gives exact agreement at every angle when the effective margin is nonpositive. |
| [WholeCurve](WholeCurve.lean) | `hidden` applies the published PEACHES layer to the full curve. `no_ceiling` gives an obstruction for every strictly positive angle uncertainty if no transverse bound is available. |
| [Staggered](Staggered.lean) | `certificate_same`, `price_same`, `retain_certificate` use Room A's `AllPeaks` for a common rotation and a sufficient per-probe error allowance. |
| [Rational price checker](tilt.py) | A separate check of examples with bounds on sine and cosine and direct calls to A's [layout verifier](../../a/bracket/triad.py). [Results](../../EVIDENCE.md) |
| [Four-state reader](read_frame.py) | The [two position readings](frame.board.json) identify the relative sign within a finite list. The acquisition of a calibration symbol is an added input. [Results](../../EVIDENCE.md) |
