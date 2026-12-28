# B83 · Every square

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../every-square/MAP.md) · [Record](../../results/rows83.json)

## Can one ellipse explain every single print through six decimal places?

502,160 horizontal rows on seven printing grids. Check the original and perturbed constants.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Solve the parent roots by integer square root. Bound the signed slack at the next two vertices. |
| [Rust](../../../every-square/reader/rows.rs) | Bisect each row independently on both curves. Report the first crossing disagreement. |

**Shared inputs** · Same conic coefficients and row ranges. The program checks the same precision on each axis.

**Match** · 20 queries · 12 expected rejections · two orders and two builds.

An additive integer shift of −2,964,862 still passes this row comparison. One step lower fails on the six-place display.

Flip byte 2008640 counting from zero in reply 4 counting from one. The comparator has to locate the altered reply.

**Boundary** · The shifted comparison is finite. The B83 proof supplies the universal result for the unshifted ellipse.

The program checks finite cases. Each theorem has its own inputs. See SevenExactlyMinimumLaw in the [statement inventory](../../../every-square/common/EverySquare.terms).

[Earlier programs](../../results/program83.txt) · [Integer and Rocq](../../results/paired83.txt) · [Lean real geometry](../../results/real83.txt)

From one-witness run `python3 -B compare.py 83 --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`7717b3cad4f65a7519ed8176702666da62fa6016d389a1c2282d7f71a29f6cbc`
