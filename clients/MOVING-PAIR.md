# The two labels that move with the cutoff

At cutoff seven we used labels 10 and 11. Keep the same spacing at every positive cutoff `H`: use `q = H+3` and `q+1`. Start from the balanced Möbius row. Set the weight at label 1 to zero because that label reads zero everywhere and its weight would still affect the billing window.

An amount `a` adds `a × ((k mod q) − (k mod (q+1)))` to the reading at address `k`. Everything before `q` stays put, including the entire exact prefix. At `q` the reading changes by `−q × a`. Given the baseline and that single new reading, a recipient can recover the amount. The Lean theorem `at_seven` connects this family to both directions of the original example at every address. [Formal rules](MovingPair.lean)

## Pick a direction and an amount

Try `a = ±1/(2q)` for a half-unit change at the first affected address. The two settings have the same sum of absolute coefficients and therefore exactly the same billing window. If the better full turn lowers the bill below the original, use it. Otherwise take a smaller turn that fits inside the original window and earns a strict saving. The implementation can return zero when its bounds certify neither saving.

For the calculation, write `e` for the original error, `p` for the difference of remainders, and `w = 1/[k(k+1)]` for the weight at each address. Within one fixed window let `C = Σ w e p` and `D = Σ w p²`. The change in bill is exactly `a²D − 2aC`. Positive `C` favors a positive coefficient. For a smaller turn the checker halves the magnitude until the original window covers it and the signed saving dominates its quadratic cost. Lean proves that a nonzero rational saving exists whenever a positive radius fits in that window and its correlation is nonzero. [Finite-window identity and existence proof](MovingPair.lean)

| Cutoff | Labels | Accepted coefficient | Change at the first affected address |
| ---: | --- | ---: | ---: |
| 4 | 7, 8 | +1/448 | −1/64 |
| 7 | 10, 11 | −1/20 | +1/2 |
| 16 | 19, 20 | +1/4864 | −1/256 |
| 1,024 | 1,027, 1,028 | −1/2054 | +1/2 |

At four, both full turns cost more than the original. The smaller turn strictly improves the bill while keeping the original 15-cell window. At seven, the full upward move earns its longer 51-cell window. A separate Lean client rechecks both examples on the actual rational bills.

## What passed

On 4 December 2026 Hearthline tested this rule on Dust for Chris. At every cutoff from **1 through 256**, plus **512 and 1,024**, both full turns and the original row passed `bill² ≤ H+1`. Of the 258 selected nonzero turns, 174 used the full half-step and 84 used the smaller setting. Every selected turn strictly improved the original bill. The largest certified upper bound on a selected bill was **0.244085**, rounded up. Its cutoff was 1. The experiment used each row’s own window.

An independent calculation at **H = 16,384** covers **every** rational turn of at most half a unit at the first affected address. It prices 4,194,304 baseline cells. Their sum is at most 0.042222705725. The rest of the baseline energy is at most `16384² / 4194305`, because the pointwise baseline error is at most 16,384 and the remaining cell weights telescope. Allowing a turn adds less than one to the whole energy. Consequently every such bill is below 66, and its square is below 4,356 against a budget of 16,385. This is a separate cutoff. The shorter calculation also ran at 7 and 1,024. [Exact integer checks](../checks/moving_pair.py)

The full-window sweep computes the Möbius floor sum by its first differences and bounds charges by directed integer rounding. At cutoffs 1 through 10 a separate implementation sums literal residue weights as exact fractions. The short-window check independently sieves the complementary divisors, encloses the last Möbius coefficient, and bounds all later addresses analytically. Lean verifies the floor formula, prefix, decoder, sign criterion and tail bounds for all cutoffs. Python supplies the larger finite counts.

## What a single pair can change

For every positive cutoff, any move up to a half-unit at `q` changes the whole squared error by at most `(H+1/4)/(H+3)`. The original and adjusted bills, each measured in its own window, differ by **less than two units**. Thus a baseline bill at least two above `√(H+1)` is beyond the reach of every turn of this size. Even for an unrestricted amount, the saving over the original bill is at most `C²/D` when the original window has positive curvature. Lean proves both bounds.

There is also an upper bound in the other direction. The cheaper full turn costs at most the baseline's whole energy plus `1/[4(H+3)]`. This follows by averaging the two opposite turns. Their signed interactions cancel and the remaining quadratic charge starts at `q`. [Bounds for every cutoff](MovingPair.lean)

The optional [two-label price](PAIR-PRICE.md) now sharpens the bound beyond the first complete period. At cutoff seven, where the labels are 10 and 11, the earlier pointwise cap on the unscaled tail from address 110 was 10/11. The new upper bound is 221/660 for the entire tail and every finite window starting there. In the bill the isolated square carries an additional factor of `a²`. [Connection to the actual worksheet curvature](MovingPairPrice.lean)

## Replay

From the pinned independent checkout, using its existing Mathlib dependencies:

```sh
lake build CleanPeaches
mkdir -p .lake/build/lib/lean/clients
for module in FirstPower PrefixRepair; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/clients/$module.olean" "clients/$module.lean"
done
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/clients/MovingPair.olean clients/MovingPair.lean
python3 checks/moving_pair.py
```

Use `--json` for all the integer enclosures. For a short replay, use `python3 checks/moving_pair.py --through 10 --also --head 7`. The precursor modules are optional research clients. The package's default build and signed Rust reader retain their existing source subject.

After building the [pair-price proof modules](PAIR-PRICE.md#use-it-when-a-question-calls-for-it), run `lake env lean -DwarningAsError=true clients/MovingPairPrice.lean` to check the connection to this worksheet.

## Unresolved

The [signed-turn chapter](SIGNED-TURN.md) settles the existence of a strict improvement at every positive cutoff and compares finite-window and whole-energy directions. The square budget still requires a quantitative saving.

The goal is a passing row for **arbitrarily large** cutoffs. A sufficient arithmetic estimate for the cheaper full turn is `H × meanAbsError(H) + 1/[4(H+3)] ≤ √(H+1)` along such a sequence. Here the mean is the baseline's mean absolute error on the unit interval. The existing client identifies its baseline with −B_(H+1) on reciprocal cells. Equation (1.16) gives convergence of this mean to zero via the prime number theorem. The rate in our sufficient estimate is still missing. Proposition 4.6 concerns convergence of the full sequence in the squared norm and allows the growing budgets tested here. [Báez-Duarte, equations (1.14)–(1.16)](https://arxiv.org/pdf/math/0011254v1#page=4) · [Proposition 4.6](https://arxiv.org/pdf/math/0011254v1#page=18)

The next analytic question is how much baseline error accumulates in the early part of a growing window. The short-window bound makes the rest explicit. A proof of the square budget at arbitrarily late cutoffs would already give the repository's zero-free conclusion for real part greater than 3/4 away from the pole. A uniform bill at most one along arbitrarily late cutoffs would meet every integer-power budget and imply the independent RH target. Both implications keep their hypotheses. [Square-budget implication](FirstPower.lean) · [Unit-budget implication](MovingPair.lean)
