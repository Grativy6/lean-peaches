# When does a shift disappear?

[Experiment](index.html) · [Argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

23 December 2026 · Christopher D. Pang with Hearthline

Move one row counter ahead by D. Advance both counters one step at a time and compare the number of legal reports modulo m. How long do they have to agree before you can stop?

**At allowance k, k consecutive agreements suffice.** The same block length works for every modulus and starting row. No smaller length works uniformly. Try **Wait for reading 17** and move the slider one step right.

## An exact period

The legal count S(n,k) is the sum of the first k + 1 binomial coefficients in row n. Each coefficient counts subsets of labeled runs. For positive k and m, the least positive shift preserving all readings, even on a late tail, is

    P = m × ∏ (largest power of p at most k), over distinct primes p dividing m.

The meter hides precisely the multiples of P. At k = 17 and m = 42 this gives 42 × 16 × 9 × 7 = **42,336**. The simpler shift 42 × lcm(1,…,17) is 514,594,080. Try halving the exact shift.

If k = 0 every count is one, so every shift works. Modulus one also hides every shift. Lean treats modulus zero as exact equality. For k > 0 that leaves only shift zero.

## Read it the other way

Fix D instead of the meter. For k > 0, take the k ordinary differences S(n+i+D,k) − S(n+i,k), starting anywhere. Their greatest common divisor is

    D / gcd(D, lcm(1,…,k)).

This gives all the moduli that hide D at once. In particular lcm(1,…,k) is the least universal multiplier in the earlier comparison with a reference row.

When n > k, reserving one shared overflow answer costs an extra bit exactly when S(n,k) is a power of two. For any such hit at odd k ≥ 3, take D = n+1. The common divisor above must divide four. If k + 1 is not a power of two, it must be one. The later hit at k = 3 and n = 23 really needs four.

## Unresolved

The odd restriction restates the known divisor screen as an observation about any k consecutive readings. It leaves open whether any odd allowance from five up has a later hit.
