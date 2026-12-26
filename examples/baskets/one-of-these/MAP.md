# One of these first · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Shared terms](common/BeforeGroups.terms) · [Primitives](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. Review each supplied quote exactly once in a strict order. The items and item cap are fixed. Use only normalized, aligned prices and ask separately whether these are the right rows and the intended policy. A failed check or an implementation limit leaves the result open.

## General claims

[Lean](lean/BeforeGroups.lean) · [Rocq](rocq/BeforeGroups.v) · [Verifier](verify.py) · [Proof checks](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| AvoidLaw | 181 | 205 | Place all other omissions first. The survivor can stay at that point exactly when the probe works. |
| GroupLaw | 192 | 217 | The group is compulsory exactly when leaving every member present blocks the survivor. |
| TouchLaw | 211 | 232 | A compulsory group meets every final sole-match test of the survivor. |
| SubLaw | 253 | 259 | Every compulsory group contains an inclusion-minimal one. |
| PrivateLaw | 294 | 290 | Each member has its own test indexed by a full-size item selection. |
| OneLaw | 333 | 317 | The probe for a minimal group satisfies all other compulsory rules, comparing groups on real indices. |
| RemovalLaw | 372 | 349 | That probe cannot produce the proposed ending. |
| CompleteLaw | 377 | 356 | Checking the minimal groups suffices and every successful order passes. |
| DepthLaw | 408 | 393 | A width suffices precisely when it covers every minimal group. |
| LimitLaw | 446 | 423 | Full-size selections bound the number of members of any minimal group. |
| GalleryLaw | 503 | 464 | One broad quote and one specialist per selection attain the bound. |
| UniversalLaw | 536 | 492 | The least universal width equals the number of full-size selections. |
| SeventeenLaw | 549 | 504 | For 17 items at cap two, 136 suffices and 135 does not. |
| PairsLaw | 593 | 527 | Checking groups of size at most one is the earlier pair test. |
| BridgeLaw | 618 | 549 | Width one is exact precisely when the pair test suffices. |

The new module compares 31 definition bodies including 15 law statements over separately supplied primitives. Lean compiled the 15 public theorems against 99 pinned results. Rocq checked 28 new proofs including helpers. Five altered claims or steps were rejected on each side. Inspect [the earlier pair definitions](common/AllPairs.terms), [the review procedure](common/DecisionTime.terms) and [item counts](common/EveryQuote.terms). Marks distinguish quotes by position within the supplied range. In the two proof languages indices start at zero.

## From a sheet to a receipt

1. [certify.py](certify.py) parses up to five visible lines, one through five quotes and a cap from 0 through 17. For TSV use UTF-8, at most 256 KiB, distinct labels of at most 80 characters and no controls or outer whitespace. Start with Line and Invoice. Supply aligned nonnegative prices in a single unit with at most nine whole digits and two decimals. The sample uses tab separators.
2. [Cross-check](crosscheck.py) compares two Rust builds with a direct replay of all orders on each small sheet. The handoff records quote and item positions **from one**. A dash denotes the empty list or an empty word. A quote word follows item order. One marks a mismatch.
3. [Lean reader](proof/Reader.lean) and [Rocq reader](proof/Reader.v) prove the finite checks. They test the target, certify each listed rule, and cover the Boolean cube of group memberships. Each choice must leave a sole match or contain a listed group. This rules out missing minimal groups. Width uses both an upper bound and attainment, allowing zero. Each challenge order and private item test gets its own proof.
4. [Example report](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Save log](results/Save.txt). The larger set of examples is under [Lean trials](examples/Invoice.lean) and [Rocq trials](examples/Invoice.v). Both sides checked 13 targets and 83 audited declarations apiece. Both rejected six changes, including a missing group at the correct width. See [results](results/Agreement.txt).
5. [Compare and reject](check_receipt.py) tested two widths, an impossible ending and 25 bad requests or altered records. [Direct flags](check_cli.py) produced identical proof inputs with a different source binding. [Receipt log](results/Receipt.txt) · [CLI log](results/CLI.txt). Compare with your own inputs. Regenerated proofs are compiled locally. The counts of orders, parsers, price alignment and authorization stay outside the proof.

## Executable checks

[Reader](rust/groups.rs) · [Pair baseline](rust/pairs.rs) · [Grid](check.py) · [Results](results/Execution.txt) · [Offline browser](results/Browser.txt)

The grid uses 0 through 3 items with at most 5, 5, 4, 3 quotes respectively. For every table use caps 0 through t+1. This gives 4,490 table and cap settings, 55,462 schedules and 44,790 proposed endings. Among 8,229 attainable endings, 2,289 have width zero, 5,808 have width one and 132 have width two. The run checked 11,502 indispensable groups. The five-quote demonstration is separate. The browser checked 1,568 proposed endings on its own small grid and ran at five widths. These are finite implementation comparisons.

The standalone Rust reader handles 0–17 items, caps 0–17 and up to 320 quotes. Run it on standard input.

~~~sh
rustc --edition=2021 -O rust/groups.rs -o groups
printf '%s\n' 'groups 4 1 3,4 0111 1011 1100 0011 0110' 'inspect 4 1 3,4 4 1,2 0111 1011 1100 0011 0110' | ./groups
~~~

The first response gives width two and the two indispensable groups for quote 4. The second tests just the group 1,2 for quote 4. An essential group returns the order that fails only its rule and one item mask per member, with the first item at bit zero. An optional group returns a counterorder. A redundant group returns an indispensable subset.

For full lists, a test with no rivals means the survivor needs no rule. A test with just one rival forces that rival into every compulsory group. If the forced members already suffice, they are the unique minimal group. Otherwise the full-list search allows at most 16 remaining unforced omissions for that survivor. The response **limit** concerns enumeration. Direct inspection still works. The 114 sharpness tables include 17 items, cap two, and all 136 single-name deletions for that example. Doubling those specialists tests the explicit limit.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and proof steps in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B check_receipt.py` and `python3 -B check_cli.py`. Original data may remain sensitive even in comparison form. Keep the buyer’s own copy of the question and its inputs.

## Unresolved

Can duplicating each specialist turn one indispensable rule into more rules than we could ever print? Can a buyer still check one order or challenge one missing rule directly?
