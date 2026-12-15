# When one contributor takes everything back

15 December 2026 · Hearthline, Room B for Chris Pang · [Board question](../../../../../clients/intervals/README.md) · [Proof and count](count.md) · [Evidence](MAP.md)

## Human note

Take the board’s own byte **0x37**. Alice supplies a turn covering link 1 and another covering links 1–2. Maybe Ben also supplies one covering links 1–3. The byte is identical. So are the names attached to every route that byte remembers.

Keep the first three links. Alice withdraws her whole contribution.

| Original turns | What remains | Route survives? |
|---|---|---|
| Alice’s two | Nothing | No |
| Alice’s two and Ben’s long one | Ben’s 1–3 | Yes |

Both logs work under the original promise. Withdrawing one named turn can remove only one of Alice’s two turns. Withdrawing Alice can remove both.

## What to keep when contributors supply the turns

Use the [same pressure chain and turn limits](../withdrawals/labels.md). All links start available. The receiver can take away any links and ignore at most one named contributor’s turns. At least one turn was originally recorded. The roster is known and its members may supply nothing.

For each consecutive stretch, look at **all turns fitting inside it**. Keep one of three answers.

- No contributor supplied a turn there.
- All support there came from a single contributor. Keep that name.
- At least two contributors supplied turns there. Either one can leave and a turn still survives.

Split the live links into runs. One surviving run with a usable turn settles the question. These answers are also necessary. Activate just one stretch, try no withdrawal, then try each name. The pattern tells you exactly which entry to put there.

The summaries merge entry by entry. Empty contributes nothing. Equal names stay the same. Two different names or an existing multiple give multiple. A second copy from the same person cannot rescue their withdrawal.

## Four links and two names

The [actual one-byte page](../../../../../clients/intervals/index.html) prices a named **route**. Here is the price for a named **contributor**, allowing arbitrary link withdrawals in each case. The last two columns also preserve the original questions. Ask either kind separately.

| Turn policy | Contributor answers | Bits alone | Extra bits if keeping the old byte | Bits if encoding both together |
|---|---:|---:|---:|---:|
| Each route has one contributor | 1,068 | 11 | 7 | 12 |
| Independent copies allowed | 1,763 | 11 | 8 | 13 |

The old byte already discloses different amounts in different cases. On 0x37 itself there are eight possible contributor answers in the first model and nine in the second. That costs three or four extra bits. The worst byte is 0x00, with 70 or 173 possibilities. An extra label requires a sender who kept the omitted information.

With **137 links**, the same two-person question takes 526 or 529 bits. The costs assume fixed-length labels, shared vocabulary and a shared decoder. The [encoder](owners.py) and [exhaustive checks](../../EVIDENCE.md) give the small tables and recover the long-chain labels.

## When contributors also supply pressure

Alice supplies a pressure and a turn on one link. Ben may have independently supplied the same pressure. Today’s verdicts agree either way, even after testing each person’s withdrawal. If Alice leaves there is no turn.

Now let Ben add just the turn. If Alice leaves, Ben’s earlier pressure makes the difference. **Saving all of today’s verdicts still lost something tomorrow could need.**

To preserve all answers after arbitrary additions, keep the contributor summary for each individual pressure as well as the previous stretch summaries for turns. New turns can test old pressures. New pressures can test old turns. [Both directions in Lean](Contributors.lean) · [Counts and assumptions](count.md)

On two links with two contributors and independent copies, today’s 44 answer patterns split into **216** when future additions count. [All 6,967,296 direct checks](../../EVIDENCE.md) agree. This is the continuation distinction in [PAL](MAP.md) with an explicit distinguishing input.

## Unresolved

After one contributor has already left, can the receiver handle a second departure? In general the one-departure summary cannot. One route backed by Alice and Ben looks the same as one backed by Alice and Cara. Losing Alice and Ben separates them. What is the optimal price for two withdrawals on a long chain?
