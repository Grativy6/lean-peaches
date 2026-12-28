# The receiver has a valid book

[Run the desk](index.html) · [B01 handoff comparator](../cold-reader/handoff_check.py) · [The original handoff exercise](../cold-reader/ENGINEERING.md) · [Results](results/joined.txt)

A bench exercise for a versioned interface. Use two valid dictionaries and hold the reported value fixed. An implementation can pass every test against its own directory and still name somebody else’s result when the endpoints disagree.

## Try the lookup

Use the first slip, EdgeLaw with mark 3. The sender uses Book A. The receiving bench uses Book B. Both have the 101-module list and an 18-mark alphabet. A selects B08 Scope, B selects B25 Dispatch. Both accept. The two meanings are described in the [B08](../one-name/MAP.md) and [B25](../repeat-business/MAP.md) proof maps.

The example packets carry a local fingerprint of the ordered 101 marks, one-based in basket order. Each is the SHA-256 digest of the compact ASCII JSON array of marks, with no spaces or final newline. The graph, normalization rule and basket order are fixed here. A real interface also needs an agreed way to identify those. The comparison does not authenticate the input.

~~~sh
python3 -B ../cold-reader/handoff_check.py examples/book-a.json examples/book-b.json
python3 -B ../cold-reader/handoff_check.py examples/book-a.json examples/book-a.json
python3 -B ../cold-reader/handoff_check.py examples/bare.json examples/bare.json
~~~

Run the commands individually. The first should return 1 and flag the assignment. The second returns 0. The third also returns 0 after removing the only field that distinguishes the books. An equal result answers only the question asked of the supplied copies. Keep the sender’s reference separately from the receiver’s transcription.

For a particular conflicting slip and two known candidate books, **one reliable bit** selecting the book is necessary and sufficient in the absence of side information. The same visible slip has two different correct owners, so a constant cannot distinguish them. This is a conditional information cost. It excludes distributing the two books and confirming a trustworthy selection. An interface can instead negotiate a shared version once or ask for the fully qualified name.

## Try an older approval

[The B02 test](carry.py) uses the [unchanged issuance library](../revisions/rust/offer.rs) and a [new client](carry.rs). The test covers all 126 nonempty two-price schedules up to six offers, seven age bounds and three mark counts. It compares each accepted record to the final accepted issue under all eight settings of the three host assurances.

Of 10,088 comparisons per assurance setting, 2,646 are current, 4,310 are older within the limit and 3,132 are too old. With all assurances set, **1,442** older in-range records have the current price. The mark correctly distinguishes them. For the 3,132 expired cases, asserting the age limit falsely yields **824 false matches**. Omitting any one assurance produces an unresolved answer. The reported counts cover this test population only.

With one step of allowed delay and two marks, issue A, A, A. The first and third marks coincide. If transport lies about age, a receiver accepts the first as current. A buyer-only mark and a completed agreement can also serialize identically on the same issue. Record identity and authority need separate evidence.
