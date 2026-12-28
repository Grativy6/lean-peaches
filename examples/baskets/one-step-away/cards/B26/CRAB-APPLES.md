# B26 · Two dates at a time

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../two-dates-at-a-time/MAP.md) · [Record](../../results/rows26.json)

## Which pairs of dates are enough to test a whole rule?

Every simple graph on two through six dates. Five schedules on 17 dates, including a 4,096-edge repeat, and eight invalid requests.

| Reader | Method |
|---|---|
| [Python](../../relay.py) | Search for paths before keeping each comparison. Flood the resulting groups and suggest bridges. |
| [Rust](../../../two-dates-at-a-time/rust/calendar.rs) | Relabel connected components after each useful link. Keep a forest and exhibit a cut on failure. |

**Shared inputs** · Dates start at 1. The first useful links are kept in order. Added links start at date 1.

**Match** · 33,879 queries · 8 invalid. Two builds · queries in both orders · changed reply located.

Two isolated teams can run 64 checks on 17 dates and still miss the link that a 16-edge chain would include.

Changing reply 8 in memory must identify its position. The original answer is `linked 000 1,2 -`.

**Boundary** · Connectivity checks the schedule. The promise needs every admitted history to pass every selected comparison.

Find NetworkLaw in the [paired statements](../../../two-dates-at-a-time/common/Calendar.terms).

[Original replay](../../results/original26.txt) · [Earlier check](../../../two-dates-at-a-time/check.py)

From the one-step-away folder, run `python3 -B relay.py 26`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`46bfa5dadded32cadd5e77d0617e9823b43438195a4befe646e5f31a14e10777`
