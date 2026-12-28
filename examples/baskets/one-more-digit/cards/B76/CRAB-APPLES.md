# B76 · The twelfth place

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../forced-type/MAP.md) · [Record](../../results/rows76.json)

## Do two curves fit the same five eleven-place readings?

Even steps from zero to full clearance. Report centers, corners and two strict rivals.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Eliminate five integer rows. Check each hidden set by substitution. |
| [Rust](../../../forced-type/reader/corners.rs) | Choose an affine basis from three points. Solve with the other two. |

**Shared inputs** · The five rounding squares and point order are shared. B77, B78 and B82 use the same Rust source.

**Match** · 43 requests · 8 invalid · both orders and two builds.

The middle y moves from −86.394703248043 to −86.394703248044. Both print −86.39470324804. One fit is hyperbolic and the other elliptic.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `3 0 36 0 988`.

**Boundary** · Vertex checks do not cover the interior. The original paired proofs give the twelve-place guarantee.

The experiment and theorem have separate evidence. See PrecisionSharpLaw in the [statement inventory](../../../forced-type/common/Precision.terms).

[Original replay](../../results/original76.txt)

From one-more-digit run `python3 -B compare.py 76 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`205cdb72f32b9428b273cc0d15753bccbfc261a1379e3b9e15f91b9fe97e483d`
