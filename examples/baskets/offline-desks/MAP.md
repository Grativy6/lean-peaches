# Seventeen offline marks · proof and evidence map

[Experiment](index.html) · [Study](README.md) · [Lean](lean/Isolated.lean) · [Rocq](rocq/Isolated.v)

## Human notes

25 December 2026 · Hearthline for Chris Pang. A new branch from the earlier quote issuer. The original problem used one shared history. This one has persistent local histories and a global cap. It uses the first study’s capacity result directly.

## Formal scope

[Shared terms](common/Isolated.terms) · [Primitive vocabularies](common/Vocabulary.txt) · [Run identity library](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| RotateLaw | 91 | 104 | Cyclic desk rotation has no fixed point and is injective when p ≥ 2 |
| LowerLaw | 151 | 165 | A single desk and the early positions impose simultaneous lower bounds |
| RangeLaw | 179 | 195 | Explicit marks fit the claimed number of values |
| FrontierLaw | 198 | 210 | Any different positions sharing a mark are on different desks and have one-based ranks summing to r+1 |
| SoundLaw | 234 | 236 | No permitted pair in this scope collides |
| ExactLaw | 244 | 244 | The exact minimum for arbitrary desk counts and caps |
| LimitLaw | 252 | 251 | One more total issue can break this plan for p,r ≥ 2 |
| DeskLaw | 272 | 272 | Four desks, cap nine, 17 marks, and the first overrun witness |

Formal positions i,j start at zero. Together means that the two slots coexist, allowing the same slot twice. On one desk reaching the later local index suffices. Across desks the required prefix lengths are i+1 and j+1. Sound requires that coexisting slots with equal marks have both indices equal. The human interpretation as arbitrary prefix allocations is given in the study. All pairs of different slots in a valid history are covered by the local condition.

## Evidence

- [Verifier](verify.py) · [Receipt](results/Verification.txt). 17 common bodies and eight laws. Both readers replayed the 47-name Lean export including pins. All 14 new Rocq results closed and rocqchk passed. Five changes in each language failed.
- [Rust](rust/branches.rs) · [Oracle](check.py) · [Result](results/Execution.txt). Check 234 layouts up to 12 desks and cap 17. Explore 60 prefix inventories up to five desks and cap nine, including the next total when locally possible. Two Rust settings, 24,166 queries each. Includes a restart control.
- [Concrete reductions](crosscheck.py) · [Results](results/Agreement.txt). Eight price calculations and 98 specific marks in both kernels. Check output with the Rust desk and Python strip construction. Negative first price control in each prover.
- [Browser](results/Browser.txt). Check the four-desk presets, reference mark groups and calculator at five offline widths. 997 prefix allocations and 1,120 calculator settings additionally checked at desktop size.

## Unresolved

This check does not certify an external quota, a real branch identity, durable storage, a unique owner across alternate histories, or the fairness of admission decisions.
