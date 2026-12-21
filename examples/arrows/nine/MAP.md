# Check map · The dependent nines

[Result and diagrams](README.md) · [Turn the five lines](index.html) · [File digests](SHA256SUMS)

18 December 2026 · Chris Pang reopened the dependent-nines question. Hearthline_Codex-Math prepared this study. The model is unchanged from [Five solids, one ruler](../edge/README.md).

## Which part earns which claim?

| Check | Input and method | Result |
| --- | --- | --- |
| Prior exclusions | [At most eight](../center/LOWER.md), [ranks seven and eight plus balanced split](../edge/EXCLUSIONS.md) | [Earlier replay commands](../MAP.md#quick-checks). These results are dependencies. |
| [Halfway center](PROOF.md) | `fold`, `line`, `two` branch on the rank of the six icosahedron multiplier rows | [Zero](affine-final.log) · [One](line-final.log) · [Two](shapes-replay.log) |
| Two shifted encodings | `reduced`, `omission`, `seven` cover one exceptional length and optional supports | [Rank six](affine-final.log) · [Rank seven](shapes-replay.log) |
| A plane of shifted encodings | `stars` generates the midpoint quotients, filters and matches D line relations | [Full replay](complete-stars.log) · [Last fourteen](last.log) |
| Claim about real coordinates | [ThreeShells.lean](ThreeShells.lean) checks the sign contradiction, five-line pattern, common plane and chords | [First 13](shell1.log) · [Final 17](extra-lean.log) with axiom audit and two checkers on one export |
| Odd readings | [Separate residue lemma](ODD.md) | [Pass](odds.log). Optional, independent of the case reductions |
| Thirteen work | Re-ran the [previous exact verifier](../edge/verify.py) against its [certificate](../edge/certificate.json) | [Fifty corners and ninety edges](upper.log) |
| [Restricted ten](TEN.md) | Fix the six original directions, baseline center and I orientation | [Opposite shifts](final10.log) · [Remaining masks](masks.log) |
| Drawing | [Offline browser test](browser.cjs) compares coordinates, plane, chords and angles, then tests controls and rotation | [Four widths](browser.log) |

The written proof explains where the computations enter. The formal part covers algebra and explicit coordinates. The finite enumerations remain subject to implementation and coverage review. Only the 17-result export describes the current Lean file. The earlier log predates the four plane and chord lemmas. The axiom allowlist was propext, Classical.choice and Quot.sound.

## Short replay

Keep this directory beside the earlier two studies as in the portable package. With Linux Python 3.12 and NumPy, leave assertions enabled. The last-fourteen check takes the final candidate list as supplied. The small odd test and previous construction use only the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -B last_fourteen.py
python3 -B odd.py
python3 -B ../edge/verify.py
```

## Case replay

Recorded on Ubuntu 24.04 with Python 3.12.3, NumPy 2.5.4 and GNU g++ 13.3 with OpenMP. Use one invocation of [replay.py](replay.py) without `--part` for all seven parts, or the following split. Generated binaries and tables go to temporary directories. The host must permit execution there. No network or solver is needed. The recorded times vary by machine and parallel load.

```sh
export OPENBLAS_NUM_THREADS=1
python3 -B -u replay.py --part line --jobs 5
python3 -B -u replay.py --part fold --part reduced --part omission --jobs 2
python3 -B -u replay.py --part two --part seven --jobs 2
python3 -B -u replay.py --part stars --jobs 4
```

The [source directory](check/) contains the case tests. The driver imports the existing sign and coordinate tables from the [previous exclusion code](../edge/exclusions/). Parallel order is immaterial. A preliminary run stopped at a guard of 160 directions before the final filters. The largest observed value was 168. The input check now allows 256. The final C++ star stage checks its own smaller bound on the filtered data. The affected checks ran again to completion. An initial drawing had a sign copied incorrectly at D. The coordinate test caught it and both the corrected page and controls passed.

For the earlier dependencies use the following commands.

```sh
python3 -B -u ../center/check/replay.py --jobs 6
python3 -B -u ../edge/exclusions/replay.py 6
python3 -B -u ../edge/exclusions/rankseven.py 8
```


## Other checks

Run the two experiments with ten separately. They play no role in excluding nine.

```sh
python3 -B -u try_ten.py
python3 -B -u more_ten.py
```

For [check_lean.py](check_lean.py) use Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 with compiled dependencies on LEAN_PATH. Put lean, leanexport, leanchecker and lean4lean on PATH. The display test uses Node with Playwright and Chrome. The drawing itself works offline with no packages.

```sh
python3 -B check_lean.py
node browser.cjs
```

## Unresolved

The [current free interval](../README.md#unresolved) is 10 to 12. The [attempt with ten](TEN.md) leads into the [orientation search](../turn/README.md).
