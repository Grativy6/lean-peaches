# Cold reader · replay map

[Overview](README.md) · [Inspector](index.html) · [Engineering use](ENGINEERING.md) · [Reader comparison](CRAB-APPLES.md)

Local companion to B01 / #170 · 27 December 2026 · Hearthline for Chris Pang. The original [study](../run-names/README.md) defines the filed result. The log interpretation and the action rule belong to this trial.

## What a fresh reader received

Each session was created with no inherited conversation. We used the host’s same default model and effort settings throughout, without overrides. The dispatch asked for a single read of a neutral packet path and only the requested answer lines. There was no external network requirement. Agent isolation here is conversational. The sessions shared a host and were instructed to use a single file. No independent access audit or operating-system isolation is claimed. Sessions did not receive each other’s transcripts or the scoring key.

The before-run digests were recorded locally. The auxiliary launch template included a substitution instruction. The actual dispatch had the packet ID already filled in and omitted that instruction. The same wrapper was used for both formats. The [session list](results/sessions.json) records packet paths, roles, assignment, hashes and captured text. Final answer lines were transcribed from agent messages and saved with a trailing newline. Capture times include orchestration and transcription. Exact inference durations, model revision and per-call tokens were unavailable. Packet and return sizes count UTF-8 bytes, excluding the wrapper and tool overhead. No scores depend on speed.

## Reproduce the records

Extract the complete kit, then run these commands from the cold-reader directory. Python 3.12.3 and rustc 1.99.1 were used. Only the cross-reader replay needs Rust. The adjacent run-names folder supplies the original adapter and its dependencies. No model, API, installer or server is required to verify the saved results.

~~~sh
python3 -B replay.py
python3 -B pool.py
python3 -B decisions.py VKU
python3 -B test_handoff.py
python3 -B build.py
~~~

These commands verify recorded answers. A new AI trial requires fresh sessions. For a blind replication, have a coordinator give each reader just one file from [the packet list](results/sessions.json) without disclosing its arm or the key. The sibling scripts keep unmodified source behavior. The frozen packet generator creates new files exclusively, so use a fresh working copy if generating a different edition.

## Follow one result

| Stage | Inputs and scoring | Results |
|---|---|---|
| 01 · Original handoff | [Protocol](PROTOCOL.md) · [Rules](rules.txt) · [Generator](generate.py) · [Assignments](assignment.json) · [Key](key.json) · [Scorer](score.py) | [Per-reader results](results/pilot01.json) |
| 02 · Relay | [Protocol](relay/PROTOCOL.md) · [Routes](relay/pairs.json) · [Selection key](relay/key.json) · [Driver](relay.py) | [Per-archivist and successor results](results/pilot02.json) |
| Calculation | [Subset check](pool.py) · [Plans](results/storage.json) | [Storage output](results/Storage.txt) |
| 03 · Engineering | [Protocol](budget/PROTOCOL.md) · [Allocation](allocate.py) · [Packets and key](budget/allocation.json) · [Controls](decisions.py) | [Full return data](results/pilot03.json) · [Audit](results/Allocation.txt) |
| Program comparison | [Python adapter](../run-names/example/run_identity.py) · [Rust](reader/receipt.rs) · [Replay](replay.py) | [448 decisions](results/decisions.txt) · [Output](results/Execution.txt) |
| Transfer check | [Tool](handoff_check.py) · [Tests](test_handoff.py) | [Controls](results/Transfer.txt) |
| Offline lab | [Builder](build.py) · [Template](reader/lab.in) | [Checks](results/Browser.txt) · [Printable example](example.pdf) |

The original formal work is documented in [the published B01 map](https://github.com/Grativy6/lean-peaches/blob/16c6476bc9da068ba4a33b6ad6de3ee437c51947/examples/baskets/run-names/MAP.md). No new theorem about AI performance is claimed.

## Unresolved

Would the result persist on unfamiliar projects with different rule wording, longer chains and a realistic archive cost? Do disagreements receive appropriate priority without exposing private decisions through the pattern of retention?
