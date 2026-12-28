# The ledger number · basket 53

[Start](README.md) · [Interactive reader](index.html) · [Argument](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward workshop. Local follow-up to basket 52. The question concerns additional fixed-width identifying information on top of shared observations.

## Proofs

[Shared statements](common/LedgerNumber.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Lean](lean/LedgerNumber.lean) · [Rocq](rocq/LedgerNumber.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Common law names, omitting the final Law | Scope |
| --- | --- |
| Listing, Distinct | The generated list contains exactly the valid schedules in the selected group and has no duplicates. |
| Ceiling, Fibonacci, Binomial | Sharp bounds over all schedules and over a specified number of trades. |
| Achieve, Equality, Singleton | All groups reach their respective bounds on a block of ones. This is the only shape attaining the full bound, allowing external zeros and the empty run. |
| Tags, Worst | Exact fixed-width feasibility for this catalog and for every profile with the same number of available singles. |
| Page, Number, Separate | Each in-range page is valid and every admitted vector has exactly one index. |
| Trade, Witness, AllLedgers, OneName, Realize | Link the list model to the [earlier equations](common/TwoMore.terms). Every valid profile can arise from a pair of reports. |

The formal catalog uses a list of natural numbers per schedule, including a trailing zero. The numeric mode 0 means all totals and mode j+1 means j additional trades. The formal page accessor has a default outside its range. Only an in-range position identifies a ledger. The reader checks the range before returning a value.

The new modules share 28 definition bodies including 18 laws. The Lean replay covers 18 public theorems and 70 pinned results, with 36 private helpers in the new source. Both Lean readers take the same export. Rocq checked 52 new declarations including helpers. Eight deliberate changes failed in each language. Matching term text with reviewed vocabulary provides an inspectable correspondence. The primitive meanings and the premises still require human review.

## Executables and receipts

- [Rust](catalog.rs) counts suffixes by the number of trades, then walks a single branch to find or recover a page. It uses checked integer arithmetic and no external crates. [Python](check.py) uses a binary split on the first available exchange, plus direct products on small examples. [Results](results/Execution.txt) cover 6,434 small profiles, 41,034 round trips per build, 15 larger or boundary profiles and 28 controls. The two earlier [Rust](previous/twomore.rs) and [Python](previous/check.py) files are pinned copies from basket 52. Cross-checking recovered 24,212 distinct count ledgers on 19,204 small compatible report pairs.
- [Browser checks](results/Browser.txt) cover five offline screen widths, reversibility on all 35 pages of the main example, the four saved inputs at desktop width, and a product enumeration comparing 41,034 lookups. The browser uses exact integer counts. It saves only the requested CSV.
- [Concrete proof driver](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Lean cases](examples/Tables.lean) · [Rocq cases](examples/Tables.v) · [Results](results/Agreement.txt). Eleven requests yielded 71 audited declarations including the 17-singleton arithmetic check. Eleven altered proofs failed per prover. The 17-singleton proof checks all 2,584 possibilities as a count and the 792 possibilities with exactly five trades via the general singleton theorem.
- [Receipt writer](certify.py) · [Comparison tests](check_receipt.py) · [Results](results/Receipt.txt). Four exact inputs, 61 refusals. The original CSV bytes, selected page, claim, proof texts and implementation digests travel together. The comparison path regenerates the sources. The proofs begin with the numerical data, and the program-to-proof checks concern the tested instances. No end-to-end compiler or binary guarantee is claimed.

## Replay

Open index.html directly. For full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No extra Python packages are needed.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
~~~

[Compare an individual input](README.md#replay-a-handoff). The proof generator accepts compatible reports with 1–9 original groups, two extra new groups, up to 64 cases per row and up to 15 available singles. Choose a page from 0–4095 and a total of 0–64 or a star. A requested total outside the possible interval yields an exclusion proof. A page outside a nonempty catalog yields a separate index exclusion. Incompatible reports are returned to the previous check before numbering.

The standalone Rust reader accepts 1–128 capacities totaling at most 128 available singles. Compile with `rustc --edition=2021 -O -C overflow-checks=true catalog.rs`. Use one request per line. The standalone mode uses a star or the number of **trades**. For the CSV, supply the **whole double count** instead.

~~~text
sizes 4,2,3,2,4
get * 29 4,2,3,2,4
get 2 9 4,2,3,2,4
find 2 2,0,0,0,0 4,2,3,2,4
~~~

The first line returns the counts by trade total. The next two recover the same schedule under two different scopes. The last looks up its index. Invalid schedules, out-of-range pages, an empty group and a single surviving page have separate responses.

## Unresolved

If a buyer needs to read the total first and stop there, how many bits does the whole handoff need? Can one prefix per total save the extra bit in this example?
