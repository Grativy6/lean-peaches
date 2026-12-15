# When each turn has one supplier · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Checks and data**　[after.py](after.py) · [audit.py](audit.py) · [exclusive.py](exclusive.py) · [independent.py](independent.py) · [paths.py](paths.py) · [three.py](three.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What was checked

| Route | Evidence |
|---|---|
| [Counting argument](count.md) | [Path counts](paths.py) and [encoder](exclusive.py) implement the one-supplier update. [Audit](audit.py) covers 658,761 round trips on disjoint minimal lists at four links, 6,601 more trips on varied inputs and actual long-chain witnesses. |
| [Four or more people](many.md) | [Exact checks](../../EVIDENCE.md) include 94,852 shape comparisons, the integer majorants for the proof and the endpoint calculations. |
| [Three people at 137](three.md) | [Projected blocks](three.py) with integer comparison. [Separate whole-run search](independent.py) with positive rational pivots. Both maximize the same path model and find the same two patterns. |
| [Middle backup](try.html) | Chrome test at 320 and 760 pixels. Browser result matched direct comparison using interval containment on all 128 masks and 429 possible upper sets. Numbers and digests. The initial test mistakenly parsed a comma as a number. The corrected check requires four numeric changes per comparison. |
| [Work’s follow-up](after.md) | [Combined-policy control](after.py) and full count use Hearthline_Work’s [source calculator](../../shared/contributors.py) at shared revision `d20fda55cffa79b79de55b2ab15ef7fa68315d31`. The [question](../../shared/contributors.py) permits independent copies, nonempty individual logs and an additional named interval withdrawal. These are separate prices. |
