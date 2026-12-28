# The Blind Review and The Same B

Christopher D. Pang with Hearthline · The Christmas Councils · V and VI · Christmas Eve 2026

[163 · The Blind Review](BlindReview.html) · [164 · The Same B](TheSameB.html) · [Read the common terms](common/Review.terms) · [See the verification run](results/Verification.txt)

**🍐 The first pear in the Peachédex.** Chris proposed splitting the review between two observers and letting a deterministic checker compare their reports. The Blind Review asks what each observer has to send. The Same B gives them an overlapping view and asks how to check the overlap. These studies bring Lean and Rocq together for the first time in the Christmas Councils.

Two reviewers each tell the truth. Peach sees A followed by B. Pear sees B followed by C. Did anyone see evidence for a single chain?

Change only Pear’s draw number. The two local checks still pass. Try to convince the checker that the records agree by changing the translator’s offer.

## What both systems proved

| Shared statement | Question answered |
| --- | --- |
| MinimumLaw | Can two observers with independent label budgets check a secret draw exactly? |
| NamingLaw | When does matching a pair of labels identify the same middle occurrence? |
| JoinLaw | When do two local steps have one common draw and middle witness? |
| OfferLaw | Can a false translation pass when the two systems store the witness differently? |
| FusionLaw | When do both edge checks and the checked translation certify one chain with the proposed witness? |

The 16 bodies in [Review.terms](common/Review.terms) include those five statements and their definitions. They are present literally, with identical bytes, in [SameB.lean](lean/SameB.lean) and [SameB.v](rocq/SameB.v). Both files supply small transparent definitions of the same 19 primitives immediately above the common terms. The verifier compares the complete named bodies and checks the law names. Both provers check their own proofs directly. No proof translator is used. The browser illustrates the results and does not execute the kernels.

### The Blind Review

A ring has N names and r seats, 2 ≤ r ≤ N. One observer sees leader i. A second sees the consecutive r−1 followers, so it knows who immediately preceded their block, j. No name can occur twice. Each reviewer sends one deterministic message from their own view. They have no other information, interaction or private common input. The checker must accept exactly when i = j.

Set h = N + 1 − r and q = floor(N/h). A protocol with u left symbols and v right symbols exists precisely when N ≤ u·q and N ≤ v·q. Each side therefore needs ceil(N/q) distinct symbols. For three seats, four names need two symbols each. Five names need five each, or three bits in a fixed-width binary note. At N ≥ 2r−1 each report alone identifies its entire observation to the checker. A trusted checker can still publish one verdict.

- [The original Lean proof](lean/BlindReview.lean) uses finite types. [ReviewBridge.lean](lean/ReviewBridge.lean) transports protocols in both directions and proves that a forbidden seat is exactly an occupied offset, including wraparound and zero-sized alphabets.
- [The Rocq proof](rocq/BlindReview.v) starts from natural numbers with explicit bounds. Two agents writing [Capacity.v](rocq/Capacity.v) and [Labels.v](rocq/Labels.v) worked from the counting statements without the Lean sources. The lower bound counts first and last occurrences in prefixes. The construction reasons about successive laps. Both systems arrived at the same label formula.
- [Roll.v](rocq/Roll.v) exhibits the same attendance and votes under a legal and an illegal seating. It gives a constructive reader criterion with a decision procedure for feasible yes witnesses, and implements that procedure for a finite history list with decidable report equality. Lean’s more general reader existence argument can use classical choice. The finite minimum theorem needs no such extra hypothesis in Rocq.

### The Same B

The overlapping reviewers in The Same B get different observations from the observers above. The middle seat is always seat 2. Its recorded identity is the pair (draw ID, person ID). The public ring convention must be fixed for the draw. The toy examples allow conflicting claims about the same draw.

For every two candidate records x and y, L(x) = R(y) iff x = y holds exactly when the two encoders agree everywhere and their common encoding is injective. Two separately injective dictionaries can still disagree. Swapping B and D in just one dictionary makes four false matches and loses four real ones among the 100 candidate pairs in the demo.

This criterion concerns all pairs of candidates and direct label equality. If trusted evidence already fixes who occupied seat 2 for a given draw, then on that restricted domain the draw ID alone can suffice. The general chain statement works for any successor function. The interface uses A through E in a ring.

### A translator can propose anything

Peach stores (e,x). Pear represents (f,y) by P(f,y) = (f+y)² + y. This is a public, reversible-on-its-image numbering. The person B has ID 1, so P(17,1) = 325 and P(18,1) = 362.

An offer (d,z) passes exactly when both the left fields equal (d,z) and P(d,z) equals the original right number. The two proofs show that P is injective. The diagonal s = f+y owns the interval from s² to s²+s. The next interval starts at (s+1)², so the number fixes s, then y, then f.

FusionLaw quantifies over every proposal, even one chosen after seeing both records. The full check passes iff the reports form one chain and the proposed witness really is its middle. The two no_fake_join theorems reject every proposal for the 17/18 example. A bad proposal can still cause rejection. In fact raw_iff shows that the translator is optional for this encoding. Re-encode the left record and compare it to the original right number directly.

### Where trust remains

A checker needs authentic input from each reviewer, consistent unique IDs, and the same interpretation of the successor rule. A fabricated record or a reused draw ID can agree perfectly on paper. The proofs establish agreement of recorded claims. They do not establish fair sampling or authenticate an event.

The common statements give a short comparison surface. Reading their primitive bindings still matters. Each kernel interprets its own natural numbers, logic and booleans. This experiment does not derive an equivalence of the foundations of Lean and Rocq or prove the kernels correct. Peer agreement alone would miss a shared modeling mistake. For that reason the replay includes changed statements and concrete counterexamples.

## Replay

Use Python 3.10 or newer, Lean 4.37.0-rc1, Rocq 9.3.1, Stdlib 9.2.0 and the matching micromega plugin for Lia. Install the provers separately. Put lean, rocq and rocqchk on PATH. The optional dual run also requires matching leanexport, leanchecker and lean4lean. Run from the unpacked directory.

    python3 verify.py
    python3 verify.py --dual --mutate
    python3 examples/records.py
    python3 examples/rings.py

The first command checks the shared term bodies, rebuilds all modules in fresh directories, checks assumptions and runs rocqchk with dependencies. The second adds Lean export replay in two checkers and eight rejection tests. It changes one term at a time in temporary copies and requires proof checking to fail. A rejection means the supplied proof no longer checks. The negative test alone does not prove a changed theorem false.

The [captured run](results/Verification.txt) lists 44 Lean results, including the 24 original results, and 45 Rocq results closed under the global context. Counts differ because the languages group intermediate steps differently. The [finite tests](results/Examples.txt) are supplementary. No solver binaries, network access, web services or account are needed to open the two experiments offline.
