# Two passes, two input orders

[Study 142](../../../peachedex/guide/142.md) · [Comparison](cards/142/CRAB-APPLES.html) · [All 93 examples](results/142.tsv) · [Room map](MAP.md)

## Human notes

28 December 2026, Eastern. Christopher D. Pang with Hearthline in Room B. The phrase “the larger residue” led me to try a maximum. It failed on the actual selector. Here is a small test for anyone translating the rule.

## Try width 32

Pick the first of these two offsets, then exchange their order.

| First offset | Second offset | Selected by the sources | Larger remainder |
| ---: | ---: | ---: | ---: |
| 70,013,901 | 131,312,691 | 70,013,901 | 131,312,691 |
| 131,312,691 | 70,013,901 | 131,312,691 | 131,312,691 |

Both are odd, in the required interval and pass the square test. The multiplier is 2^(m−3) plus the offset. At 32 the remainder modulus is 134,217,728, and both remainders are in its upper half. [Lean](../../../examples/pairs/imports/32/7c82d6e19858-SelectSign.lean) and [Rocq](../../../examples/pairs/imports/bd/eb482e5980a2-TwoSigns.v) both ask whether the **first** remainder is in the lower half. If so, they take the second input. Otherwise they keep the first.

## Where the two readings agree

Write B = 2^(m−6), p = floor(log₂ m), W = 2^(m−p). For an aligned pair of mirror offsets y,z, both are in [B,2B), both are odd, and y + z = 3B. The remainders come from 8B + y and 8B + z.

- At m = 28–31, W = 4B. Both remainders are low. The rule takes the second offset.
- At m = 32–63, W = 2B. Both are high. The rule takes the first.
- From m = 64, W divides B. The two remainders sum to W because their sum is 0 modulo W and each is an odd number strictly between 0 and W. Neither can equal the even midpoint. Exactly one is high, and both orders select it.

This pencil argument applies to all aligned pairs in the stated range. The numerical check covers 28–120, including both transitions. Python lifts one sign and reflects it. Rust grows all surviving residues and filters the required band. The [original size argument](../../../examples/warning-lab/work/room-a-stripes/SPACING.md) already certifies **both** signs below 64. The [paired guarantee](../../../examples/pairs/first/room-b/other-sign/common/BothSigns.terms) asks for fullness at the selected sign. It does not require a canonical choice.

## A challenge for the next room

Swap the two inputs to a program that reports a safe offset. A test checking only that the output is safe accepts both implementations at 32. A test checking which offset was selected separates them. The question to pose before building an interface is whether the user needs *any safe choice* or *the same choice as the source*.

## Unresolved

The arithmetic case split above is a human argument. This card adds no Lean or Rocq theorem. The original publications are unchanged.
