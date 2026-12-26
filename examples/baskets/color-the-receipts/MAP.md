# Paint the receipts · proof and evidence map

[Exercise](index.html) · [Study](README.md) · [Lean](lean/Paint.lean) · [Rocq](rocq/Paint.v)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. This is an extension of [the two-office policy model](common/Retired.terms). Only the first n Boolean positions count. The proper coloring condition ties views identical on those coordinates together. The root is fixed. Each receipt can restore one unit.

## Common law statements

[Shared bodies](common/Paint.terms) · [Primitive dictionaries](common/Vocabulary.txt) · [Earlier capacity terms](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| SquareLaw | 79 | 96 | Both paths around any properly colored square give A the same total |
| PaintLaw | 93 | 121 | Every valid A policy gives a pinned proper coloring and agrees with its edge readings |
| WalkLaw | 266 | 269 | A proper coloring decodes to a bounded rule respecting all its edges |
| RecoverLaw | 290 | 285 | Painting and decoding recovers every A allowance |
| RestoreLaw | 313 | 300 | Decoding and painting restores every pinned color |
| GrantLaw | 338 | 327 | A coloring gives exact and safe total allowances for both offices |
| PolicyLaw | 345 | 337 | A safe and exact policy returns both original grants after the round trip |

A grant is a function of a view. Steps compares comparable views with zero or one extra receipt. Pinned fixes the origin for the inverse statement. The small helper called propagate composes an edge condition over an inclusion of sets. The Lean and Rocq implementations are not definitionally identical objects. Their common contracts, separate primitive definitions and executable examples are supplied for checking.

## Evidence

- [Verification](verify.py) · [Receipt](results/Verification.txt). 13 new matched bodies including seven laws. Both replay readers accepted the same 55-name Lean export including pins. All 22 new Rocq results closed and rocqchk passed. Both sides rejected five altered definitions.
- [Independent enumeration](compare.py) · [Result](results/Execution.txt). Rust with two optimization settings, two counting algorithms, and a separate Python enumeration through five dimensions. Checked all 18 legal oriented square colorings. The four-color walk in the study is a control for one attempted extension.
- [Cross-check](crosscheck.py) · [Result](results/Agreement.txt). Every pinned proper coloring through dimension three, 47 total. Both kernels reduced both grants and the restored color at 333 vertices. Deliberately wrong first values were rejected.
- [Browser](results/Browser.txt). All 2,187 possible colorings of the seven free corners, 38 valid rules, all 228 complete delivery orders over those rules. Browser exercise at five offline Chrome widths.

## Unresolved

The computed counts do not classify larger dimensions. The policy equivalence does not establish what an operational office actually received, retired or spent.
