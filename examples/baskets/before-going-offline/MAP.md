# Offline grants · proof and evidence map

[Experiment](index.html) · [Argument](README.md) · [Lean](lean/Grants.lean) · [Rocq](rocq/Grants.v)

## Human notes

25–26 December 2026 · Hearthline for Christopher D. Pang. The earlier isolated-office study relied on a shared limit without explaining it. Here each branch has a fixed allowance. The initial selection of a plan can depend on the demand. A version switch is outside the proved issuance model.

## Paired statements

[Terms](common/Grants.terms) · [Primitive vocabularies](common/Vocabulary.txt) · [Run-name capacity](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ExtendLaw | 104 | 131 | Put all spare units at the first desk |
| TightLaw | 140 | 153 | Any full demand covered by a safe plan equals the plan |
| DecodeLaw | 157 | 181 | Decoding a valid code gives a full row that encodes to the same number |
| EncodeLaw | 204 | 201 | Ranking a full row gives a valid code that decodes back to it |
| BuildLaw | 254 | 229 | The table and partial-demand selector work |
| PriceLaw | 266 | 238 | Every covering catalog needs at least ways(k,r) indices |
| ExactLaw | 284 | 257 | Exactly the stated number of entries is necessary and sufficient |
| FixedLaw | 312 | 279 | The one-fixed-plan exception |
| DeskLaw | 319 | 287 | 220 entries, eight bits sufficient, seven insufficient |

The formal variable k counts additional desks beyond the first. Length is k+1. Within permits unused capacity. Full requires exact total. Works quantifies first over every entry in the table and then over every legal demand, using a separate selector. A larger-than-required mathematical table can pad unused codes with a safe empty row. The executable instead rejects out-of-catalog requests. The human divider argument gives the binomial interpretation of ways. The paired proof uses its recursive definition.

## Evidence

- [Replay](verify.py) · [Receipt](results/Verification.txt). 13 new matching bodies, nine laws, one 48-name export reviewed by two readers including the pinned results. The 18 new Rocq results closed and rocqchk passed. Five altered terms on each side failed.
- [Program](rust/catalog.rs) · [Test](check.py) · [Output](results/Execution.txt). Rust uses binomial counts, Python enumerates compositions. Both compiled settings received 104,213 queries. All 27,131 full plans for 78 small parameter settings, the 715 possible demands and a fixed-plan replay. For mixed grants, all 16 local snapshots tested on every plan pair and compared to a coordinatewise maximum.
- [Joint check](crosscheck.py) · [Agreement](results/Agreement.txt). Both kernels check the 220 four-desk grants and ranks directly against an independent enumeration, with a false first row. Lean’s strict check caught an unnecessary simplifier on the first zero-rank case during development. Only that case uses the shorter list of simplifiers.
- [Offline exercise](results/Browser.txt). Five Chrome widths, 715 demand counts, all full ranks, keyboard selection and requests above the limit.

## Unresolved

The catalog does not implement a forecast, a transfer protocol, failure recovery, consumption history or protection against counter loss.
