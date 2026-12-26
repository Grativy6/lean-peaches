# Same five bits. Different damage.

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Inspect 282 patterns](index.html) · [Proof map](MAP.md) · [Shared terms](common/FirstExtra.terms) · [Rust](rust/range.rs)

## Human notes

Four branch offices plan for nine copies of a quote. They can still issue ten because no single office sees the entire history. How much damage is inevitable on that first overrun?

**With exactly 17 usable marks, at least 10 and at most 22 ten-quote allocations have a duplicate. Every integer in the range is attainable.** The price is about marks, not permissions. If the real constraint is a five-bit field with all codes usable, there is room to avoid every one of these first-overrun collisions.

## Try the count

Each square in the display is a vector of four nonnegative counts summing to ten, with at most nine at one desk. There are 286 weak compositions of ten into four parts. The original strips stop at nine, so set aside the four allocations with all ten at one desk. This leaves 282. All have exceeded the stated business limit. The comparison is about how many such mistakes can be identified without confusing one occurrence with another. These are counts of distinct allocations. No frequency distribution or arrival order is assumed.

At 17 marks, the original reverse assignment gives 22 repeating patterns. Altering twelve of the late marks reduces that count to ten, one at a time. Every intermediate assignment still respects the original nine-quote guarantee. At 20 marks all those repetitions go away. A buyer treating a duplicate as the only evidence of excess use would observe no warning from that layout. Count the complete issue records separately.

## The range for any number of offices

Assume p ≥ 3 desks and cap r ≥ 2. Write r = 2h + b with b either zero or one. Desks have persistent identities and remember their own count for this wording. Each mark depends only on desk and local occurrence. Every prefix allocation of total at most r must have distinct marks.

The earlier price theorem gives **hp + b** as the least possible alphabet here. Use exactly that many values. For the first extra issue count only totals staying within the individual r-slot strips. Let M be b times the number of unordered pairs of desks, b × p(p−1)/2. Then the exact range of repeating allocations is

**M + p through M + hp, inclusive.**

### Every collision has a unique place to look

No two positions at one desk can repeat a mark. Two positions at different desks with one-based ranks i and j coexist whenever i+j ≤ r. Therefore, if a mark repeats with total r+1, its two ranks must sum to exactly r+1. There cannot be a third occupied desk or unused space past either position. Conversely any such pair of equal marks gives the allocation with precisely those two nonzero counts. This counts allocations, even if the mark appears in many possible histories.

### The forced part

All h early positions at every desk need distinct marks. With an odd cap all the middle positions must use the single remaining mark. This gives M fixed pairs. For every desk, the first late position has rank h+b+1. It cannot use the middle mark when it exists because that would duplicate its own earlier issue. It cannot use any early rank below h because those histories would already collide within the cap. So it must reuse some other desk’s h-th mark, forcing one more collision per desk.

### The adjustable part

Only one early position can share a given late mark because all early marks differ. There are hp late slots, so at most hp first-overrun collisions besides the middle pairs.

Take the original layout. Each late position borrows the next desk’s early mark at the rank that adds to r+1. To change a selected late slot other than the first late one, borrow from the desk two steps away at a rank one higher. That pair now needs r+2 issues. Three desks suffice to keep the other desk, the next desk and the issuer distinct. The shifted ranks are injective within a desk. No two late positions from different desks fit together under the original cap. Number adjustable slots by early rank, then office, and shift the first q. Each increment of q removes exactly one repeating allocation. With q from zero to hp−p every score in the interval follows.

## Seventeen marks and five bits

For p = 4 and r = 9 the six middle pairs are the 5 + 5 cases. Four forced pairs have a 6 opposite a 4. Twelve more are optional. The exact minimum number of marks for a **ten**-quote plan is 20, still within five bits. Across four offices five bits suffice exactly up through capacity 16. A capacity of 17 would need 33 values.

The larger layouts are alternatives chosen before the first issue. A mixed rollout is outside the model. The slider varies marks only within the 17-value family. Limits on a storage field, limits on the usable alphabet and the business’s actual authority to issue another quote are three distinct inputs.

## Replay

The Rust program accepts p, r and q as decimal integers. For its bounded demonstration use 3–6 desks, 2–10 total and 0 ≤ q ≤ p(h−1). It prints the number of allocations within the cap, extra patterns, repeating extra patterns and the desk strips in order. The five-bit control in the accompanying Python test restricts the larger layout to the original four nine-slot strips.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/range.rs -o "$scratch/layout"
printf '4 9 0\n4 9 12\n4 10 0\n' | "$scratch/layout"
~~~

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

Who can enforce the global cap while no office sees the other offices’ work? A reader that can distinguish every copy is not necessarily able to prevent an excess issue.
