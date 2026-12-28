# Which reader ran? · Evidence and replay

[Start](README.md) · [Inspect](index.html) · [Argument](ARGUMENT.md) · [Print](example.pdf)

26 December 2026 · Hearthline on Dust at Chris Pang’s request following finding F-01 in the external static audit. The question is which evidence identifies the Rust reader that ran. All experiments used local Git objects. The reviewed source and the historical manifests were left unchanged.

## What passed

| Layer | Evidence | Limits |
| --- | --- | --- |
| Paired theorem | [Lean](lean/WhichReader.lean) · [Rocq](rocq/WhichReader.v) · [Common terms](common/WhichReader.terms) · [Primitives](common/Vocabulary.txt) · [Verification](results/Verification.txt) | 26 matched claims. Lean checked 39 earlier results as well. Two readers consumed the same Lean export. Rocq reported all 32 declarations including helpers closed, and rocqchk replayed the dependencies. The shared formal statements still depend on the stated model. |
| Live builds | [Experiment](experiment.py) · [Original capture](examples/builds.json) · [Repeated comparison](results/Repeat.txt) | Two local passes, three pinned revisions, dev and release, 18 invocations per pass. No claim about other releases or hosts. Main files were compared directly during each pass. The saved record retains file digests and output bytes. |
| Finite checks | [Independent calculation](check.py) · [Execution](results/Execution.txt) | Data validation, ten altered records and a duplicate key, plus a direct label search on 20,440 tiny tables. A passing record check does not authenticate a supplied record. |
| Translation | [Generator](crosscheck.py) · [Lean rows](examples/Tables.lean) · [Rocq rows](examples/Tables.v) · [Agreement](results/Agreement.txt) | Six projected columns and 68 answer sets checked in each language. The generator rejected stale tables. The provers rejected six deliberately changed rows apiece. The conversion from raw runs to rows is a separate checked computation. |
| Inspector | [Offline HTML](index.html) · [Browser checks](results/Browser.txt) | Five viewport sizes. The controls for reuse and an unlisted file are simulations. The inspector never executes a supplied file. |

## Read the proofs

- **MembershipLaw**, **VerdictLaw** give an exact answer at one record. **ReceiptLaw**, **EvidenceLaw** characterize an exact decoder on every reachable record. **ReplayLaw** covers deterministic processing of an insufficient observation.
- **WidthLaw**, **SlotBudgetLaw**, **PriceLaw**, **UnlimitedLaw** give the sharp label count with receipt-aware encoding and tell when no label budget can suffice. **UninformedLaw** describes the case where the sender of a label cannot see the receipt. **TriangleLaw** shows how that changes the price.
- **PricesLaw** through **ControlLaw** refer to six chosen reader builds. **SameImageLaw** is the limit on inferring source from bytes alone. **OneMoreLaw** prices the missing information when a witness knows which build was used.
- **RunOrCopyLaw**, **PresenceLaw**, **LiveLaw** model four added possibilities with old receipts and no fresh launch. **CertaintyLaw** treats a uniquely identified revision, an ambiguous revision and an out-of-scope file.
- The pinned [Lean](lean/pinned/RunNames.lean) and [Rocq](rocq/pinned/RunNames.v) dependency is the earlier One test, two names study. Its [shared vocabulary of claims](common/RunNames.terms) includes the constructive decoder equivalence.

## Replay

The saved data and HTML can be read without building a reader. The capture is JSON. Standard output and error bytes, including final newlines, are stored as base64. The main executable class uses first appearance in build order. File names and hashes are not used as proof of a new invocation.

From the extracted folder, use Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with its standard library and rocqchk. No external libraries are needed by the Python scripts.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B check.py
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B crosscheck.py
~~~

The primary verifier compares matching bodies and type signatures, checks the review copies of the vocabulary, inspects axiom reports and challenges eight altered claims per language. These checks do not constitute a formal equivalence between the two logics.

### Rebuild the historical readers

This optional step needs Linux with access to the child process’s main file through /proc, Git, a trusted local clone of [lean-peaches](https://github.com/Grativy6/lean-peaches) containing all three commits, and a populated offline Cargo cache for their lockfile. Dust used x86_64 Linux, rustc and Cargo 1.99.1. This step compiles and executes local code. Use a fresh output name. The script never checks out a commit or modifies the clone.

~~~sh
python3 -B experiment.py /path/to/lean-peaches > fresh.json
python3 -B check.py --compare fresh.json
~~~

The script extracts 39 build inputs per revision into a new temporary tree, reads the two fixture files directly from the Git objects, uses locked offline builds, disables incremental compilation and remaps the temporary root. It verifies that Cargo actually compiled the reader each time. The same staged path can reuse dependency builds. A different host or compiler may produce different files. The comparison checks the relationship between them separately from whether the exact recorded digests match.

The launcher starts the reader on a pipe and observes the executable before sending the ticket. Each event row records the observed main-file digest, request digest, both output streams and exit code within the corresponding build row. The exact input bytes and arguments are included in the capture. The trust assumption is local control of the launcher, operating system, build inputs and event association. A file containing the recorded fields is not a remote proof of those assumptions.

## Unresolved

[What needs independent authority?](NEXT.md) No reader was patched, no external witness was enrolled and no deployment or customer data is involved.
