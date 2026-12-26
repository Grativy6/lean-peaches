# Who stops the third use?

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try the interruption](index.html) · [Proof map](MAP.md) · [Shared terms](common/Quota.terms) · [Rust](rust/desk.rs)

## Human notes

A supplier offers two fitting checks per part type. The old counter marks the first receipt 0 and the second 1. When the bit returns to zero, who knows that the entitlement has been spent?

*The one-bit printer* assumed the stream was already limited to two uses per key. Here we ask the counter itself to enforce that rule. Chris asked for a mathematical result a business can inspect and an implementation test that earns its place.

## The same screen, two different obligations

In the lower panel press **All fresh**, then **All exhausted**. The old bits are identical. In one world the desk must allow every first request. In the other, it must refuse every request.

If an operator always answers no, it will prevent excess use and also deny the service the customer bought. Exactness requires both permission when a unit remains and refusal when it does not.

## Price the whole machine

Fix n part types and allow exactly r uses of each. Requests can arrive in any order. Parts start unused. Each successful request spends one unit of the requested type only. On a valid history the reader must decide whether the next request for any named part is allowed. Count the full deterministic state, including any history or clock the decision can still access.

**Exactly (r+1)^n reachable state values suffice and are necessary.**

Each vector of counts from zero through r is reachable. For a lower bound, imagine copying a machine state and repeatedly asking for one particular part. Count how many more calls it would permit. This recovers the spent count by subtraction. Repeat from the same starting state for each part. Different vectors therefore need different states. The proof is about future behavior. It needs no ability to reset an actual vendor’s machine.

For the upper bound, store the counts as base r+1 digits. Read and increment only the chosen digit when permitted. A refusal leaves the state unchanged. The construction also handles a zero cap or an empty catalog. At cap two, issuing 1 exactly when the current count is one gives the earlier printer’s promise for the allowed requests.

## Price the upgrade separately

Keep all n old fields fixed at their original meaning, one bit per key with parity 0 for fresh or exhausted and 1 for used once. Can an extra field help the reader decide?

With every legacy bit zero, each key can independently mean fresh or exhausted. Those 2^n possibilities all require different answers somewhere. The extra field therefore needs at least 2^n values by itself. One extra spent flag per key works. The result concerns the width of a **separate fixed-width field** and permits any deterministic code for that field, even one computed from the entire valid history.

| Seventeen part types | Logical capacity | Minimum fixed width |
| --- | ---: | ---: |
| Printer with the two-use limit guaranteed externally | 131,072 | 17 bits |
| Rebuilt machine enforcing the limit | 129,140,163 | 27 bits |
| Retain old fields and add a separate guard | 17 original bits plus 131,072 possible values of the new field | 34 bits total |

There are still only 3^17 reachable count vectors for the upgrade. The seven-bit gap is a cost of the fixed representation. It says nothing by itself about migration costs, speed or whether a purchase is worthwhile. The sample stores the rebuilt counter in a four-byte Rust value and uses two four-byte fields for the upgrade.

## An interrupted second write

Read the two bits in the order “legacy, spent”. Moving from one use to two requires changing 10 into 01.

| Snapshot after one of the two fields changes | Observation | A reader’s problem |
| --- | --- | --- |
| Legacy first | 00 | This is the valid fresh state. A third visit could be accepted. |
| Spent first | 11 | The record is inconsistent. A reader can hold it for review. |

Rust constructs those intermediate values for all seventeen keys. The test demonstrates the difference under a two-field snapshot model. A real storage system can have additional write, caching and recovery behavior. The proof of a correct completed state does not certify an actual storage system.

## Replay

Open index.html locally. For a full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with the standard library and rocqchk, and rustc 1.99.1. No external Rust crates are needed.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The default verifier runs Lean and Rocq. The --dual option adds both readers of a single Lean export. --mutate tries five temporary changes per language.

## Unresolved

Which sequences of field writes let a reader spot an interruption? When the reader sees an impossible state, what else would let it safely finish the intended transition?
