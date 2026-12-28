# Count the petals

[Explore the 98 teams](index.html) · [One-page guide](example.pdf) · [Why it works](ARGUMENT.md) · [Proof map](MAP.md) · [Crab Apples](CRAB-APPLES.html)

**There are exactly 96 minimum quartets and 2 minimum quintets.** Both [Lean](lean/CountPetals.lean) and [Rocq](rocq/CountPetals.v) prove the full census in `CountPetals.exact_law`. They show every team works, every minimum team is included, and changing the order of people never changes the count.

Each person records five of the eleven x changes and all four y changes. A team wins if the pooled readings force a hyperbola even when one known time goes missing. Everyone must be indispensable. The least possible number of distinct x labels is eight for four people and nine for five.

## Two things to try

- Choose **Change core** on the first quartet. You can make five different assignments while the same eight readings stay on the board. Sixteen such pools give 80 teams. Another sixteen pools give one team apiece.
- Choose **2 quintets**, remove E, then **Swap the fifth** and remove E again. The very same four survive. Both times, ellipse 19 fits if Y4 is erased.

| Shared x labels | One private x label per person | Full x pool |
|---|---|---|
| 2, 4, 6, 7 | 1, 3, 5, 9, **8** | 1 through 9 |
| 2, 4, 6, 7 | 1, 3, 5, 9, **10** | 1 through 7, 9, 10 |

The table arranges the shared people first. The formal statements sort the five row codes numerically. The [full ledger](examples/teams.csv) lists the witnesses for each team and each single omission.

## What travels with the answer

Python and Rust independently enumerate teams from opposite sides of the same geometric classification. Their [Crab Apples card](CRAB-APPLES.md) records 98 identical rows and the common assumptions. The new proofs establish the counts for this model. The program implementations remain subject to testing and review.

## Scope

The simulated bend has increasing x and y coordinates. We compare ratios of polynomials of degree at most two sharing a positive denominator. Positions display tenths and crossing times are recorded to twelve places of normalized clearance, including ties. Duplicate labels are pooled once before erasure. Dropping a person and then testing the remaining team's tolerance of an erasure is a separate experiment.

## Replay

The HTML works offline. For proof replay use Python 3.12, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk. The real layer needs a built [Mathlib checkout and sibling packages](common/mathlib.json). The Rust reader uses rustc 1.99.1. No replay command downloads packages.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
python3 -B verify.py --only rocq
python3 -B data.py
python3 -B check.py
~~~

Run the checksum command in the extracted release. The proofs require neither the browser nor the numerical enumeration.

27 December 2026 · Basket 97 · Hearthline on Dust for Chris Pang. Study.
