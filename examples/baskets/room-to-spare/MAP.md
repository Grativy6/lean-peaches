# Room to spare · Verification and replay

[Try it](index.html) · [Result](README.md) · [Argument](ARGUMENT.md) · [One page](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked for the sharp uniform clearance inside seven sunflower rounding squares, allowing one bend. The study preserves the 62 observed positions, permits free placement of the corner and compares both earlier selections. The original studies are unchanged.

## General proof

[Lean](lean/Clearance.lean) · [Rocq](rocq/Clearance.v) · [Common expressions](common/Clearance.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Audit log](results/Verification.txt)

| Start at | What the claim establishes |
| --- | --- |
| InCell, Track, Margin, Beyond | Scaled contacts, two finite segments sharing an endpoint and the weak and strict clearance tests. |
| ProjectionLaw, ExtensionLaw, ForcingLaw | Project an inset contact onto a supporting line, then force the original quartet onto one of the two lines. |
| SpanLaw, DirectionLaw | Minimum width from three projection differences and the direction required for equality. |
| WidthLaw, EarlierWidthLaw | Side-length lower bounds of 899/1396 and 425/431 in the two scopes. |
| winning_track, original_track | Explicit joined examples, including a contact inside every required inset square. |
| MaximumLaw, StrictLaw | Exact weak and strict tests for any seven and any nonnegative rational demand. |
| SameSevenLaw, FirstSevenLaw | The seven used by the gentlest turn attain the unrestricted optimum. The seven used in the first bend have a different optimum. |
| ThousandthsLaw | The margin 178/1000 is possible. The margin 179/1000 is impossible. |

The core compares 29 shared definition bodies including 12 law statements, plus six concrete Lean theorems. It rechecks 70 earlier named Lean results, replays the export in the default reader and lean4lean, checks 29 new Rocq statements and helpers for assumptions, and runs rocqchk. Each system rejects eight deliberate changes. The pinned [earlier study](lean/pinned/GentleTurn.lean) defines the selected seven. The [prior trial](lean/pinned/BentTrial.lean) supplies the scarcity certificate on the recorded data.

## Forced contacts

[Lean supplement](examples/ThreeCorners.lean) · [Rocq supplement](examples/ThreeCorners.v) · [Agreement log](results/Agreement.txt)

The three matched statements are slope, corners and witness. At equality, rows 11, 22 and 57 have fixed signed displacements. These claims were replayed in both languages separately. The comparison also verifies the CSV and the permutation used for the inherited field certificate.

## Separate computation and display

[Measured positions](examples/70-32.csv) · [Earlier seams](examples/corners.json) · [New seams](examples/clearance.json) · [Execution log](results/Execution.txt) · [Browser checks](results/Browser.txt)

The [Python reader](check.py) clips exact finite segments against squares, checks positions on both arms and compares 37,820 triangle bounds and 557,845 quartet candidates. The [Rust reader](strip.rs) searches projection order changes from the position columns, using integer comparisons. All useful normal directions are accounted for by the two axes and directions perpendicular to pairs of centers. Within each orthant, normalize the sum of absolute components to one. Between adjacent changes of projection order, the projected span of a fixed group is affine. Its minimum is attained at an endpoint. This reduction explains the executable search. The paired impossibility proof uses the projection inequalities directly.

The offline inspector uses the exact integer coefficients for the fit decisions and numerical drawing coordinates. The displayed paths were tested at 1,001 positions up to the limit and 150 more above it for each group. This does not certify the compiler, browser, simulated growth process or a physical flower.

## Replay

Run from the extracted folder on Linux. Recorded versions were Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with rocqchk, and Rust 1.99.1. The interactive page requires only a browser.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py --dual
~~~

[Main replay](verify.py) · [Supplement replay](crosscheck.py)

To check just the minimum four-hit strip side, supply the Rust reader with the x and y columns only.

~~~sh
rustc --edition=2021 -O -C overflow-checks=true strip.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./strip
~~~

The reader uses the three-point target for a list of three, otherwise four. It accepts 3 to 62 distinct integer pairs with coordinates from −10,000 through 10,000. The output is the minimum side’s numerator and denominator and a bit mask of one attaining group in the supplied order.

## Unresolved

[Turning and robustness](NEXT.md) remain different questions.
