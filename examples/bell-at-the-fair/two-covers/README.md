# One Mistake, Two Covers

A PEAR from the pie fair · Christopher D. Pang with Hearthline · 25 December 2026

[Open the experiment](index.html) · [Proof map](MAP.md) · [Shared statements](common/TwoCovers.terms) · [How to grow another PEAR](PEAR.md)

## Human notes

Prompter asked whether two covers, each private on its own, could disclose every baker’s sales. Chris asked to keep both Lean and Rocq in the basket and connect the proofs to the earlier orchard.

## First, try the seventeen stalls

Every stall sold zero or one pie. Every sign reported one pie between its two neighbors. Exactly one sign was wrong. Mara covers it during two visits to the **same unchanged ledger**. Nobody sees the repair or the motion between photographs. Stalls are labeled A through Q. Sign 1 joins A and B. Sign 17 closes the ring.

The bell tells the school paper that the correction is zero.

| What Jo sees | Possible signs | Sales known |
| --- | --- | ---: |
| First cloth only | 1, 2, 3 | 0 |
| Second cloth only | 3, 4, 5 | 0 |
| Both cloths | 3 | 17 |

Sign 3 must be the mistake. Both C and D sold zero. Every other sign forces its two neighbors to have opposite sales. The whole ledger follows.

Move the second cloth to **2, 3, 4**. The survivors are 2 and 3. In either case C sold zero. All sixteen other sales can still go either way. Try **Same cover twice** and **No overlap** as controls.

## Exactly when

Start with the complete set of histories that could produce the two reports together. Count two histories as the same ledger when only Mara’s hidden choices differ.

**Every sale is known if and only if exactly one pair of fault location and corrected amount survives.** This holds for an arbitrary rule, even if the bell is silent. Every legal pair gives one ledger and the ledger identifies its unique false sign and its correction. The proof explicitly requires a witness. An impossible pair earns no verdict.

When the amount is known and any two permitted covers for the same fault can occur together, intersect their candidate sets. If the public rule rules out a covered position, remove it first. If the choices are coupled, use the actual joint rule. A location appearing in both separate reports need not admit those choices together.

| Surviving locations with amount known | What follows |
| --- | --- |
| None | The reports cannot both hold under the model. |
| Exactly one | Every sale is determined. |
| At least one increasing triple with two odd gaps | Both sales remain possible at every stall. |
| Multiple locations without such a triple | Some sales are forced and others remain open. |

The full-disclosure example needs **at least five signs** for the intersection rule. With four signs or fewer every individually private set must contain signs 2 and 3. At five, the two outer triples work. This is a count of signs. Five stalls suffice on an odd ring, and a line needs six stalls. Short lines and even line lengths are included in the proofs and search. The interactive page offers odd stall counts from five to twenty-one so both layouts can share the menu.

For two remaining signs a < b, put d = b − a. If d is odd the ledgers agree exactly at the d stalls along that interval, otherwise exactly at the n − d other stalls. The pointwise theorem DistanceLaw gives this count. For larger sets a stall is known precisely when all surviving rows agree there.

Why the odd gaps? In the sorted locations pick the first, then the first change of parity. With no change the first stall is known. Without a change back, the stall at that cut is known. With both changes, the three locations guarantee opposite witnesses for every stall. Different stalls may use different witnesses.

## What if private means exactly the same odds?

With the correction announced and all locations possible, preserving every baker’s probability of a sale on **every** report requires covering every sign. Each pair’s expected total is one plus the change from one multiplied by the probability its sign is the fault. Preserving the individual odds therefore preserves every location weight. Two identical, unmarked, all-sign covers cannot disclose more. This uses the assumption that placement is the only report. The proof uses rational weights represented by equal-sized bags of tickets.

The first puzzle protects possibilities. It can change the odds. **The silent puzzle protects the odds of every individual sale.**

1. Do not announce the amount. At any given location suppose the two corrections are equally likely. A location can have any prior weight. Swapping the correction complements every sale.
2. Flip an independent fair coin. Cover just the faulty sign or include the next one, with numbering wrapping from last to first. With at least three signs the position and the width are readable from the covered set.
3. For a zero, repeat the first width on visit two. For a two, use the other width.

Either photograph fixes the *location*. It leaves every individual sale exactly 50/50. The two possible ledgers are complements. Together, the widths identify the correction and every sale. The location was never secret here. The result does not promise secrecy of the full joint ledger distribution.

Now hold the photographs fixed and change only the rule to **Fresh coin each time**. Either correction can produce the same pair. Every sale stays at 50/50. This is why intersecting two independent lists of explanations cannot handle an arbitrary correlated release.

## What was checked

The two languages share the bodies of 37 definitions including 15 law statements. Lean imports the pinned #166 and #167 sources. Rocq develops its own parity, least-position, and weighting arguments. The proofs cover arbitrary sign counts with their stated conditions. The probability interpretations follow by counting equally weighted cases. The [map](MAP.md) distinguishes these statements, the executable checks and the assumptions.

The independent [search](check.py) builds ledgers from binary sales, without calling the Lean or Rocq implementations. On the ring of 17, 204 of 680 triples are private after the bell. Of the 41,616 ordered pairs of those triples, including repeats, 22,848 conflict, 204 preserve all individual possibilities, 2,856 disclose some sales, and 15,708 disclose every sale. These counts describe the labeled choices, not a likelihood of disclosure. [Census](results/Census.txt)

## Replay

Extract the whole kit and open [index.html](index.html) offline. All mathematical sources are included. From this folder, use Python 3.11 or newer.

```sh
python3 -B check.py
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B crosscheck.py
```

The first two checks only need Python. The full replay uses Lean 4.37.0-rc1, matching leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library, Lia and rocqchk. The default verify.py runs both languages without the optional extra Lean readers or mutation challenges. Use --only lean or --only rocq for a partial replay. No program installs tools or downloads sources.

## Unresolved

How much freedom can a public cover rule retain while ensuring that every allowed sequence of visits preserves each individual sale? Reusing one fixed private group works. The case where the group must change is a different problem.
