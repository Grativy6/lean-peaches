# One byte for tomorrow

[Open the offline page](index.html) · [What Lean checks](#proofs-and-tests) · [Counting argument](COUNTING.md) · [Workshop](../../WORKSHOP.md)

Two people have a line of four links. The first has recorded routes **1–1** and **1–2**. The second has also recorded **1–3**. Each route needs all the links in its interval, including both endpoints.

Tomorrow any links can become unavailable. The receiver may also ignore **one named route**. Will any recorded route still work?

These two logs produce exactly the same answers. If 1–3 has all its links, both shorter routes do too, so losing at most one route still leaves another. Both logs send the same byte, **0x37**. Ignore *both* shorter routes and the answer can split. The source log matters again.

## Try it with Python

The [interactive page](index.html) runs in a browser without a server. To use the client directly, Python 3.10 or newer is sufficient. From this directory choose a fresh output file.

```sh
python3 turns.py pack 4 returns.json --scope test-line > slip.json
python3 turns.py ask 4 slip.json --ignore 1 1
python3 turns.py ask 4 slip.json --ignore 1 1 --without 2
```

The first lookup returns 1–2. The second leaves no surviving route. Each lookup starts with the original packet. Naming two distinct intervals with `--ignore` in a single query returns an error. Chaining two separate answers cannot renew the original allowance.

The input is a nonempty JSON list of distinct whole intervals on links 1 through the given line length. An ignored route may be absent. Such an instruction has no effect. Repeated copies of an interval with different identities require a different model.

## Combine two selected packets

```sh
python3 turns.py merge 4 slip.json other.json > joined.json
```

Merging means taking the union of route lists in the same numbering, clock and interpretation. The receiver can combine the decoded lists and pack again. This gives the same label as packing the union of the originals. Repeating a packet makes no difference. Packet profiles, line lengths and scope names must agree. Two unnamed packets use the anonymous line. A matching name cannot establish that the underlying observations are actually comparable or authorized.

The label is a big-endian integer with enough whole bytes for the agreed length. JSON uses lowercase hex plus the line length, scope, profile and a SHA-256 digest of those fields. The envelope can be larger than the label. A label reveals its reduced list to anyone with the codebook. It supplies no secrecy, signature, permission or evidence of who recorded a route. The optional `--expect` argument on `ask` compares against a packet digest retained independently.

## Share a single answer

To share a result without handing over the whole label, run these commands from the repository root. In this example the earlier packet is in `clients/intervals/slip.json`.

```sh
python3 clients/intervals/turns.py ask 4 clients/intervals/slip.json --ignore 1 1 --chapter > route.json
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index route.json --record interval.survives > result.json
```

The output contains the selected query, scope name, digest, conclusion and a surviving route when one exists. Review these before sharing. A CLEAN PEACHES reader can open the result with `python math_shelf.py /path/to/result.json --read interval.survives`. The answer and source pointer do not run a proof.

## What gets smaller?

| Links | Possible routes | Nonempty logs | Different answer patterns with one withdrawal | Label bits |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 0 |
| 2 | 3 | 7 | 6 | 3 |
| 3 | 6 | 63 | 30 | 5 |
| 4 | 10 | 1,023 | 156 | 8 |
| 5 | 15 | 32,767 | 867 | 10 |
| 137 | 9,453 | $2^{9453}-1$ | Between $2^{399}$ and $2^{400}$ | 400 |

At 137 links the fixed label takes **50 bytes**. This prices the family of answers under a shared scheme. The raw record, names, envelope and codebook have their own costs. For repeated queries at one length, reuse a single [Codebook](codec.py) in Python. Construction takes cubic arithmetic operations and quadratic table space. Integer sizes grow with the line length.

## Proofs and tests

- [Withdrawals](../../CleanPeaches/Translation/Withdrawals.lean) proves that a retained list gives exactly the same answers, and that different retained lists can be distinguished.
- [Price](../../CleanPeaches/Translation/WithdrawalPrice.lean) relates the number of distinct lists to the least fixed label width. [One withdrawal](../../CleanPeaches/Translation/OneWithdrawal.lean) proves the two-layer description.
- [Merge](../../CleanPeaches/Translation/WithdrawalMerge.lean) checks union, idempotence, link loss and the remaining budget after an actual withdrawal.
- [Coverage](../../CleanPeaches/Translation/Coverage.lean) and [line thresholds](../../CleanPeaches/Translation/IntervalThreshold.lean) determine which families of link tests reveal all the distinctions. [Proof of the formula](COUNTING.md#how-many-missing-links-must-we-test)
- [Client tests](test_codec.py) check all logs through five links and all 180,048 four-link scenarios. [Independent count](check_count.py) checks the number of interval labels by a second computation. The ranking algorithm, exact large count and browser are tested implementations. Their code has no kernel equivalence proof.

```sh
python3 test_codec.py
python3 check_count.py 137
```

To replay the Lean work from the repository root with its pinned dependencies, run

```sh
lake build CleanPeaches.Translation
lake env lean -DwarningAsError=true checks/Withdrawals.lean
```
