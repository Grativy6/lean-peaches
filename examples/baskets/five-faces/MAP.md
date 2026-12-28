# Five faces · proof and replay

[Start](README.md) · [Inspector](index.html) · [Argument](ARGUMENT.md) · [Open questions](NEXT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward math workshop. This local study follows the paired two-line invoice calculation. All examples are synthetic.

## What each layer checks

- [Common expressions](common/FiveFaces.terms) and [primitive vocabulary](common/Vocabulary.txt). Thirty law statements among 80 matched expressions, on top of seven pinned modules. Compare [Lean](lean/FiveFaces.lean) and [Rocq](rocq/FiveFaces.v) for the separate implementations. The seven-column theorem quantifies over complementary tables by their raw four-bit column codes. It allows arbitrary column order and label reversal. Each input gives four representatives with their mates in reverse order.
- Encoding, pair data, triple data, frame data and filled tests reduce finite statements in each kernel. Key, Opposite, Support and Balance connect raw responses with normalized keys. Orient and Tally strip off the individual label choices. Detect, Faces and TwoShort compare actual equality of answers with the triangle criterion.
- Keys, Hole, Omitted, Unique and Gap determine exactly one unused key. Structure counts the nine edges and five faces once each in normalized order. Transfer and Witness connect these keys to actual distinct questions on any accepted sheet. Parity, Round, Before, End, Repair and TwoChoices account for the missing column and all distances. Invoice and Concrete tie the worked case to the original price enumeration.
- [Proof replay](results/Verification.txt). The same Lean export passed leanchecker and lean4lean. The Rocq statements and local lemmas closed under the global context and passed rocqchk. The [verifier](verify.py) also checks the retained text and twelve deliberate changes per language. Matching expressions help a reviewer compare the two interpretations. They do not prove the interpreters equivalent.
- [Rust](queries.rs) reads actual unnormalized tables. [Python](check.py) counts patterns and tests every possible complementary completion directly. [Execution](results/Execution.txt) covers 7,808 requests plus rejection and framing checks. This includes every ordering of the seven invoice questions and all 56 one-bit edits.
- [Joint replay](crosscheck.py) binds both build outputs to an independently computed count and generates [Lean](examples/Tables.lean) and [Rocq](examples/Tables.v) statements with [separate](proof/Reader.lean) [counting definitions](proof/Reader.v). [Eight tables](results/Agreement.txt) establish the actual symmetry and support flags and the complete lists of balanced pairs and identifying triples. Six additional claims link the rendered codes to those rows, prove the stated derived bit on a listed face and characterize all complementary completions. The two sheets outside the assumptions receive the direct counts alone.
- [File checks](check_receipt.py) exercise [six receipts](results/Bound.txt). The input bytes and kit digests live in the review record. Comparisons regenerate from the independent input and compile the generated sources. Only the three expected receipt files are compared. [Browser checks](results/Browser.txt) cover the visual reader separately. The page does direct counting in JavaScript. No external assets or calls are needed.

## A table to inspect

| CSV | Lean and Rocq claims | Input and review |
| --- | --- | --- |
| [bill](bill.csv) | [Lean](examples/bill/Tables.lean) · [Rocq](examples/bill/Tables.v) | [JSON](examples/bill/review.json) |
| [flip](flip.csv) | [Lean](examples/flip/Tables.lean) · [Rocq](examples/flip/Tables.v) | [JSON](examples/flip/review.json) |
| [shuffle](shuffle.csv) | [Lean](examples/shuffle/Tables.lean) · [Rocq](examples/shuffle/Tables.v) | [JSON](examples/shuffle/review.json) |
| [missing-zero](missing-zero.csv) | [Lean](examples/missing-zero/Tables.lean) · [Rocq](examples/missing-zero/Tables.v) | [JSON](examples/missing-zero/review.json) |
| [change](change.csv) | [Lean](examples/change/Tables.lean) · [Rocq](examples/change/Tables.v) | [JSON](examples/change/review.json) |
| [repeat-column](repeat-column.csv) | [Lean](examples/repeat-column/Tables.lean) · [Rocq](examples/repeat-column/Tables.v) | [JSON](examples/repeat-column/review.json) |

The first line is exactly `answers`. Eight distinct seven-bit rows follow. Each is written from question 7 to question 1. The parser admits ASCII with LF or CRLF and an optional last line ending. A full Windows file occupies 81 bytes. Original row order and line endings affect the byte receipt. The proved list uses ascending row order. Each triple is printed in ascending question order.

## Replay

Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1 were used on Linux. With those commands available, run from the extracted kit

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py bill.csv --compare examples/bill
python3 -B certify.py change.csv --compare examples/change
~~~

The separate Rust reader takes one ASCII request per line. Try

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O queries.rs
./queries <<'END'
audit 0011110,0101101,0110011,0110100,1001011,1001100,1010010,1100001
read 0011110,0101101,0110011,0110100,1001011,1001100,1010010,1100001 124
read 0011110,0101101,0110011,0110100,1001011,1001100,1010010,1100001 123
END
~~~

Read returns eight counts for answer patterns 000 to 111 in the supplied query order. Audit gives either `outside` followed by the two Boolean flags and observed lists, or `fits` followed by the seven raw codes, missing normalized key, smaller triangle, parity string in sorted row order, edges, faces, counts at distances 3/4/7 and counts after completion at 4/8. A dash denotes an empty list.

## Unresolved

[Independent checking of a suspect line](NEXT.md). No source authenticity, completeness of the supplied list, new permission to inspect, independence of evidence or universal compiler correctness follows from this kit.
