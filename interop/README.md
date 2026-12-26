# Working together with PEACHES stamps

[One answer, two signed questions](WHICH-QUESTION.md) · [The original signed review](SEVENTEEN.md)

The Lean proof and ordinary Rust reader run with zero stamps. A participant can separately sign a declaration about a specific mathematical object or use. The current CLEAN PEACHES volume and chart records have empty stamp-reference lists. No issuer occupies a privileged position.

## The two-participant question

Two people can each adopt the same pinned mathematical artifact, claim and task, and put those choices in independently attributable declarations. For that pair the exact matching terms give them a common starting point. A declared weight names the object, measure, normalization and resulting value. An assessment of confidence has its own rubric. Changing the issuer key has no mathematical effect on the measure.

| Term | Left declaration (illustration) | Right declaration (illustration) | What carries |
| --- | --- | --- | --- |
| Local replay | allow | allow | Both explicitly agreed to that use on this subject. |
| Integral skew lattice weight | one | two | Their normalizations differ. Doubling a measure doubles the mass it assigns the same set. |
| Share the notes | allow | omitted | Only the left issuer spoke to this action. |

## Use the existing Book

The optional Python adapter calls the Book of PEACHES’ read-only Floor v1 checker on both original envelopes. It then compares their declarations with the local file you select. Install the optional dependency in a virtual environment and run

    python -m pip install -r interop/requirements.txt
    python interop/compare_stamps.py checkpoints/fixed-quadric.sources.sha256 left.floor.json right.floor.json

For this comparison, each participant can use `application/json` declaration bytes with the profile below. The example is **unsigned**. Fill in the digest of the exact artifact on which you intend to collaborate. The checkpoint manifest fixes the listed proof and interpretation files; run `sha256sum -c checkpoints/fixed-quadric.sources.sha256` from the project root to check those bytes.

```json
{
  "profile": "clean-peaches.working-terms/1",
  "artifact": "sha256:<64 lowercase hex digits>",
  "claim": "CleanPeaches.Quadric.ChartData.measure_allowedShifts",
  "task": "weigh the allowed skew family",
  "decisions": {"measure": "skew", "integral-lattice-mass": "one"},
  "permissions": {"local-replay": "allow"}
}
```

## Tying both declarations to an actual Lean entry

For the integrated named-receipt edition, select `checkpoints/named-receipts.sources.sha256`. Export `--record-at named-receipts receipt.state` or `--record-at named-receipts receipt.row-edit` and pass its lookup with `reader/keystones/named-receipts.json` to the comparator. Two people can also use this same full subject with `rh.root` and `reader/keystones/ordinary-rh.json`. Each packet’s own digest identifies the observations being interpreted. [Named receipt worksheet](../docs/chapters/NAMED-RECEIPTS.md)

To work together on this edition, choose `checkpoints/named-receipts.sources.sha256`. Both participants can inspect the same source and independently choose their own task, decisions and permissions. The following commands export the RH record and compare two envelopes against the actual declaration from its index.

    sha256sum -c checkpoints/named-receipts.sources.sha256
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --record-at named-receipts rh.root > root.lookup.json
    python interop/compare_stamps.py checkpoints/named-receipts.sources.sha256 left.floor.json right.floor.json --lookup root.lookup.json reader/keystones/ordinary-rh.json

For the signed change use `row.slope` with `reader/keystones/signed-change.json`. For the finite receipt theorem use `receipt.price` with `reader/keystones/worked-handoffs.json`. The same command can name an externally supplied chapter covered by the chosen manifest. The Book implementation reads the signed envelopes. The mathematical comparison preserves exact integers and decimals, and distinguishes an omitted field from an explicit null. [Worked handoffs and vocabulary exchange](../docs/chapters/TRANSLATION.md)

To work at the earlier fixed-quadric subject, export its lookup and pass the original index with the two envelopes.

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --record chart.label > chart-label.json
    python interop/compare_stamps.py checkpoints/fixed-quadric.sources.sha256 left.floor.json right.floor.json --lookup chart-label.json reader/keystones/regular-chart.json

Use the checkpoint SHA-256 under `artifact`, the entry’s Lean declaration under `claim`, and the task each participant actually accepts. The adapter checks the index against the manifest and compares the full entry and chapter with the exchanged record. A change in the answer, its scope or an extra field changes what can be accepted. Two signatures naming a different theorem can agree with one another while failing to match this entry. The signed terms still belong to their individual issuers.

Each question defaults to the checkpoint that first supported its complete exchange record. If both sides choose the newer content-scale checkpoint, export with `--record-at content-scale chart.label`, pass `checkpoints/content-scale.sources.sha256` to the comparator, and put that digest in both declarations. For a full source replay at the older fixed-quadric checkpoint, use its [original revision](https://github.com/Grativy6/lean-peaches/tree/43882a94556f76c9751e3e33bb1d6f35f8e5dd79). An earlier checkpoint can only carry a question whose actual index bytes it committed to.

The unit-box checkpoint supports all the earlier indices and adds the complete chart bound and the finite multiplier calculation. Two declarations can choose that subject with `--record-at unit-box quadric.place` and `checkpoints/unit-box.sources.sha256`. The mathematical proof takes no issuer as an input. [The unit-box chapter](../docs/chapters/UNIT-BOX.md)

For this full distribution the subject file is `checkpoints/ordinary-rh.sources.sha256`. Export `--record-at ordinary-rh rh.root` and pass the returned record plus `reader/keystones/ordinary-rh.json` to `--lookup`. Each participant chooses the mathematical claim `CleanPeaches.riemannHypothesis`, the shared task and their own declarations. Their agreement is scoped to that subject.

The matching fields are an application-level convention. The Floor envelope stays exactly as specified by the Book. Sign with a tool and key chosen by the issuer. A single declaration can be checked directly with the Book; this particular comparison takes two. The output reports the issuer IDs, stamp IDs, digest of each declaration, issuer-claimed times, optional rubric references, and which decisions or permissions agree, differ or were supplied by only one side. Repeating a stamp gives one issuer key. A different artifact or task is flagged even if the permission strings coincide.

The comparison reports exact wording. Identifying the people behind the keys, interpreting conditions, applying a rubric and deciding whether the issuer can grant a particular use belong to the participants. The tool takes no action on a permission entry. The tests generate temporary, independent fixture keys in memory and discard them. [Book of PEACHES specification](https://github.com/Grativy6/book-of-peaches/blob/6b12e184ad90e8cc210e90511e39ea3838fe7459/FLOOR.md) · [Reference checker](https://github.com/Grativy6/book-of-peaches/blob/6b12e184ad90e8cc210e90511e39ea3838fe7459/peaches_book/floor.py)
