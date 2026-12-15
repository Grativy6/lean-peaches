# When one contributor takes everything back · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Contributors](Contributors.lean)

**Checks and data**　[audit.py](audit.py) · [future.py](future.py) · [owners.py](owners.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Checks

| Route | Scope |
|---|---|
| [Contributors.lean](Contributors.lean) · [replay](../../replay.py) | The six named results in `RingLab.Contributors` include merge preservation and necessity under arbitrary common additions. The theorem is structural, with nonempty routes, singletons and a surviving contributor. Lean 4.33.1 with warnings as errors, Leanchecker and Lean4Lean, 33 declarations including generated dependencies. |
| [owners.py](owners.py) · [count.md](count.md) | A hand proof gives the recurrence, the number of labels and the price. A Python implementation counts, ranks, decodes, merges turn tables and answers withdrawals. Shared names and policies must be agreed before merging. |
| [audit.py](audit.py) · [Original check](../../EVIDENCE.md) | Enumerates raw logs independently of the recurrence and matches every decoded table to its direct answer pattern for five chain and roster sizes under both policies. Checks 4,096 three-link mergers and 98,304 answers. Compares forward and backward counts at 137 links for two, three and four names and exercises four large labels. |
| [future.py](future.py) · [Original check](../../EVIDENCE.md) | With independent support for pressure and turn, tests every pair of initial log and addition at one and two links, every permitted withdrawal and every mask. The larger counts use the product proof and the recurrence. |
