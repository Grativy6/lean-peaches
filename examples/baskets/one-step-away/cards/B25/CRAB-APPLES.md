# B25 · Repeat business

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../repeat-business/MAP.md) · [Record](../../results/rows25.json)

## Can two harmless-looking packets together reveal the sender?

Three dates. All pair labels and blanks for rings 3–6, selected wraparound labels at 17. Four direction rules and seven invalid requests.

| Reader | Method |
|---|---|
| [Python](../../relay.py) | Enumerate complete allowed direction words and their masked observations. Collect the possible senders at each prefix. |
| [Rust](../../../repeat-business/rust/dispatch.rs) | Carry bit sets of surviving clockwise and counterclockwise candidates through the deliveries. |

**Shared inputs** · One fixed exceptional index, consistent dates and ring labels. A blank advances the clock.

**Match** · 23,599 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

R1+R2 followed by R1+R5 identifies R1 under free choices. Under one unchanging direction, no sender fits.

Changing reply 1794 in memory must identify its position. The original answer is `31 3 1 1`.

**Boundary** · A zero mask says the declared rule cannot explain this log. It alone says nothing about the cause.

Find ScopeLaw in the [paired statements](../../../repeat-business/common/Dispatch.terms).

[Original replay](../../results/original25.txt) · [Earlier check](../../../repeat-business/check.py)

From the one-step-away folder, run `python3 -B relay.py 25`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`996fbfb9970057605f6e9759c54653bd0f4043697f4326f8ffe18555bea6cb24`
