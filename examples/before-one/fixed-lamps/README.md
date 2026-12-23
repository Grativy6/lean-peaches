# Before One · Fixed lamps

**Workshop 51 supplement · Christopher D. Pang with Hearthline · 23 December 2026**

[Try both panels](index.html) · [Original experiment](../index.html) · [Proof](FixedLamps.lean) · [Check the result](#replay)

Put one point in the middle of two overlapping rings. Both light up. Now take it out and put one point at each end. Both light up again. A pair of yeses gave us a perfectly good description of two lamps.

**When does a reading earn the number one?** Start with a fixed set of sites and one unchanging world. Each question asks whether anything is present in some chosen subset. We allow the empty world, any singleton and all larger subsets. Every reading is exact. A consistent record certifies one occupied site precisely when it contains a yes and the no answers have ruled out every site but one. The largest set of survivors is itself a compatible world. If any second site remains, that world disproves the claim.

Here we count occupied sites. Two things in the same site still occupy one site. The argument needs the frame, an equality rule and a reliable reading. It leaves the source of the reading open.

## Can you write the last question before the first answer?

Try **42**. One site, number 26, returns `011010`. Add 16. Exactly the same six answers. With the opportunity to choose one last question, ask whether anything outside 26 is present. This time the answer changes.

The original proof gives the optimal adaptive price. The new [Lean proof](FixedLamps.lean) settles the fixed version for every finite size.

| Sites | Questions set in advance | Only the last question depends on earlier answers |
| ---: | ---: | ---: |
| 4 | 4 | 3 |
| 17 | 6 | 6 |
| 35 | 7 | 7 |
| **36** | **8** | **7** |
| 42 | 8 | 7 |
| 64 | 8 | 7 |

With m positive questions the fixed capacity is **choose(m, ⌊m/2⌋)**. The adaptive capacity is **2^(m−1)**. Zero questions work only on an empty frame. These are worst-case bounds for this presence test.

Give every site a label listing the lamps it lights. If one label fits inside another, adding the first site to the second changes no answer. An empty label also fails against the empty world. Consequently every pair of labels must be incomparable by inclusion. The original `panel_iff` proves this test works both ways. Sperner’s theorem in Mathlib bounds the size of such a family. For the matching construction, take all labels with ⌈m/2⌉ lit lamps. The upper middle size makes the one-lamp case work too. A single site lights exactly that many. Any two different sites light more between them.

Seven fixed lamps can handle 35 sites. **Site 36 is where waiting earns a lamp in this range.**

## Replay

Use the [Lean version](lean-toolchain) and [Mathlib revision](lakefile.toml) in this folder. From this directory, with the pinned dependencies available, run

```sh
lake env python3 -B check.py
```

The [driver](check.py) needs Python 3.11 or later, leanexport, leanchecker and lean4lean. It checks the shared [original source](../BeforeOne.lean) against its digest, then changes exactly two old tactic names from `if_neg` to `ite_eq_right` in a temporary directory. The five new theorems and their dependencies use Lean 4.37.0-rc1 with Mathlib. The original study retains its own Lean 4.24.0 replay. [Recorded run](replay.txt) · [Display checks](browser.cjs).

## Scope

Occupancy is fixed throughout the questions. The result counts occupied sites, so several objects in one site remain indistinguishable.
