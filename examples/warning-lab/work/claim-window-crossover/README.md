# From missing roots to fewer possible hits

22 December 2026 · Christopher D. Pang with Hearthline. Uses the stripe proofs from Room A. [The joined proofs](StripesToHits.lean) · [Dependencies and replay](MAP.md).

## The handoff

The rooms shared a definition. A binary root is a root of the cleared polynomial $k!\sum_{j=0}^k\binom Xj$ in the 2-adic integers. A hit is a row where adding one shared overflow answer increases the optimal fixed width for reporting exact subsets of up to k labeled changes.

Room A bounds how many binary roots there can be. The main room proves that, above a specified threshold, every hit needs a root of its own. Combining the two bounds subtracts each proved loss from the ceiling on possible late hits.

## Two pairs at once

For every nonnegative integer t, take the swap allowance

$$k=1{,}082{,}027{,}908{,}414{,}798+2^{53}t.$$

**There are at most k − 4 distinct hits n with ⌊log₂ n⌋ ≥ T(k).** For these allowances put $w=k(\lfloor\log_2 k\rfloor+3)$ and $T(k)=2k(3w+4)+2w+2$. The definition used by Lean is `Window.Roots.bound`. Its equality to T for k ≥ 35 is the earlier `Window.Roots.switches` theorem.

For t = 0 the ceiling on this tail is 1,082,027,908,414,794. The cutoff is extremely large. The proof uses two local losses and works without constructing an entire period. It supplies no new example of a hit.

## Other classes

Each of the 21 verified tests in [Room A’s table](../room-a-stripes/StripeTable.lean) yields at most k − 2 hits in the corresponding tail at k ≥ 16. These are sufficient tests. The row family k ≡ 29 modulo 4096 is outside both original stripes. A separate finite check counted 989 covered residues among 16,384 in one common period.

## Unresolved

The statement for a complete list needs control of the early rows. The theorem `whole_if` explicitly asks for that evidence. We have not supplied it for the enormous progression above. We also have not used Room A’s broader written argument about arbitrarily many missing places as a premise.
