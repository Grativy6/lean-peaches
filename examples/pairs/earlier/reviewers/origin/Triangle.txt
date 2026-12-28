# Three Reviewers 🍑🍐🔔

**The Christmas Councils · VII**

Christopher D. Pang with Hearthline · Christmas Eve 2026

[All seven councils](../../../WORKSHOP.md#the-christmas-councils) · [Offline council tree](../index.html) · [Peachédex 165](../../../peachedex/guide/165.md) · [The Same B](../fusion/README.md#the-same-b)

*Can three reviewers agree on every overlap and still have no single draw that fits all three?*

Open [ThreeReviewers.html](ThreeReviewers.html) offline. Try **The puzzle**, **Flip the last rule**, then **Add a spare pair**. Under **Can you find all four failures?** the three buttons cycle through every locally agreeing example. The experiment works offline. The proof drawer includes a standalone copy with the original sources and verification record.

## Give the third reviewer a bell

In *The Same B* we checked whether two reviewers meant the same occurrence of B. Here everyone already means draw 17. Each seat carries one bit. A bit can stand for a choice between two candidates particular to that seat. The same bit at different seats need not denote the same person. There is no other restriction on the eight draws in the demo.

| Reviewer | Permitted pairs | Claim |
| --- | --- | --- |
| Peach · AB | 00, 11 | A = B |
| Pear · BC | 00, 11 | B = C |
| Bell · CA | 01, 10 | C ≠ A |

Every shared seat has exactly the same possible values on both reports, {0,1}. Every individual pair has a partner on each neighboring report. Even fixing Peach's 00 looks fine twice. Pear can use 00 and Bell can use 10. Put those two witnesses together and Pear needs C = 0 while Bell needs C = 1.

**The partners existed separately. They could not be chosen together.**

With one exact pair per reviewer, equality on all the overlaps already gives a common assignment. The uncertainty in this example lives in the lists of alternatives. A further rule on complete draws is a different source of failure, treated below.

## The only four binary failures

Let P, Q, R be arbitrary lists of allowed AB, BC, CA pairs, treated as sets. Full agreement means the two reports at each seat allow exactly the same set of values there. We require nonempty lists. The definition `Local` checks that P is nonempty and all three projections match. This forces Q and R to be nonempty too.

**The three lists are locally agreeing and have no joint draw if and only if each list is exactly “same” or exactly “different” and an odd number of them say “different”.** No determinism assumption is required.

The Lean proof follows an allowed AB pair to BC. A return step must exist by agreement. It must land on the other A, or the draw would close. Repeat. After six steps, the walk has visited each value of each seat. Every remaining possible pair would close a triangle with two already forced steps. All three lists are therefore permutations, and the loop flips its starting bit.

The Rocq proof first shows that a fixed A cannot allow two outputs. Find an incoming C and a predecessor B of that C. The edge from A to this B would complete the draw, so at most one B remains. A walk around the corner forces the complementary row. Rotate the argument and compute the parity. Conversely one or three flips reverse either starting bit, while all projections remain full.

| Among 4,096 ordered triples of tables | Count |
| --- | ---: |
| Nonempty lists with full overlap agreement | 405 |
| Of these, no common draw | 4 |
| At least one draw, with some allowed pair lost | 236 |
| Every allowed pair occurs in a draw | 165 |

Each table has four independent membership bits. Both provers enumerate all twelve bits, verify the Boolean tests against the logical predicates, and certify 4,096, 405, 4 and 165. The middle count is 405 − 4 − 165. These are exact counts of labeled tables. They say nothing about how likely a real reviewer is to submit each table.

## Three different questions

1. **Does one draw exist?** For any value domain, form the two-step relation T = {(a,c) | some b has P(a,b) and Q(b,c)}. A draw exists exactly when some (a,c) in T has R(c,a). For deterministic total maps f, g, h, this says precisely that h ∘ g ∘ f has a fixed point. A fixed point for one start suffices.
2. **Does every allowed pair survive?** Precisely when each AB pair has a two-step return through BC and CA, and likewise for the two rotations. Different pairs may use different draws. In the spare-pair preset both 000 and 111 work. CA 01 never does.
3. **When does the arrangement of fields guarantee success for every set of reports?** For scopes X, Y, Z, the answer is

   **X ∩ Y ⊆ Z  or  Y ∩ Z ⊆ X  or  Z ∩ X ⊆ Y.**

   Here a report is a nonempty set of possible rows. An overlap compares entire combinations on shared fields, including correlations. The fields are Boolean and there is no separate global constraint. One reviewer can serve as the center if it sees the whole overlap of the other two. Fix a center row, find matching partners at both ends, and paste. To extend a particular end row, choose its center partner first. This proves that the very same condition guarantees every row survives.

   If all three containments fail, choose a field in each pairwise overlap hidden from the third. These three fields must be distinct. Enforce same, same, different on them. Leave all other fields free. This produces a failure on any such shape. A triangle permits a failure. A specific set of lists on it may still work.

Both constructive shape proofs use a finite list covering the shared fields only. Extra entries and repetitions are harmless. Their direct pasting and explicit obstruction constructions have no finiteness requirement. Lean also proves the unrestricted biconditionals with classical logic.

The shape criterion is the three-scope case of the join-tree characterization in relational database theory. See Beeri, Fagin, Maier and Yannakakis, [On the Desirability of Acyclic Database Schemes](https://research.ibm.com/publications/on-the-desirability-of-acyclic-database-schemes), JACM 30(3), 1983. Their global consistency condition corresponds to preserving every row. We also check the weaker question of at least one draw under nonemptiness.

## When the public rule covers all three seats

Even exact pairs can reconstruct an assignment that a separate public rule rejects. Suppose legal draws must have an even number of ones. AB 00 comes from 000, BC 01 comes from 101, and CA 10 comes from 011. Each pair occurs in a legal draw. They agree and force 001, which is illegal.

**A rule L on three seats can be enforced exactly by a conjunction of three pair checks iff** for every a,b,c,x,y,z,

    L(a,b,z) and L(x,b,c) and L(a,y,c) imply L(a,b,c).

Each witness supplies one pair. If the implication holds, use the three projections of L as the checks. Conversely, if some pair checks implement L, all three checks on the mixed draw are already witnessed. This also explains why adding an invisible condition can undermine an otherwise valid conclusion about legality.

## Proof map

| Result | Lean | Rocq |
| --- | --- | --- |
| Arbitrary lists, exact records, fixed points, odd flips and explicit example | [Triangle.lean](lean/Triangle.lean) | [Triangle.v](rocq/Triangle.v) |
| Universal shape, every-row extension and explicit failure | [Shape.lean](lean/Shape.lean) | [Shape.v](rocq/Shape.v) |
| Additional legality rule and the 001 example | [Policy.lean](lean/Policy.lean) | [Policy.v](rocq/Policy.v) |
| Tables, reflection and exhaustive counts | [Census.lean](lean/Census.lean) | [Census.v](rocq/Census.v) |

[Common terms](common/Triangle.terms) · [Full verification record](results/Verification.txt) · [Independent enumeration](examples.py)

The 21 shared bodies include eight laws. The verifier matches them byte for byte in the Triangle and Policy sources, with transparent primitive definitions at the top of each file. The declarations and proofs are native to each system. Shape and Census have separately written statements and implementations. Inspect their correspondence via the table and the names below. Agreement of the texts is a check on the formulation. Each kernel checks its own interpretation.

| Meaning | Lean name | Rocq name |
| --- | --- | --- |
| Draw for every matching nonempty instance | Shape.finite_shape_iff | Shape.shape_law |
| Every local row extends | Shape.finite_extend_iff | Shape.extension_law |
| Some matching instance fails | Shape.finite_failure_iff | Shape.failure_law |
| Table decisions match the logical tests | Census.agrees_spec, fits_spec, carries_spec | Census.local_spec, fits_spec, carries_spec |
| Four counts | Census.total, matching, impossible, preserved | Census.census |

## Replay

Use Python 3.10+, Lean 4.37.0-rc1 and Rocq 9.3.1. Put lean, rocq and rocqchk on PATH. No Mathlib or additional Rocq libraries are needed. Run these commands in the extracted directory.

    python3 examples.py
    python3 verify.py
    python3 verify.py --dual --mutate

The first command is a lightweight independent enumeration. The second compiles the modules from source in fresh temporary directories, checks dependencies and assumptions and runs rocqchk. The last run additionally needs matching leanexport, leanchecker and lean4lean. It replays the same Lean export in both checkers, then requires both proof scripts to reject each of five changed claims. A rejection records the failure of the original proof on the edited claim.

The captured run reports 62 named public Lean results and 50 closed Rocq results, including supporting lemmas. All eight shared laws and the finite shape results use no axioms in either system. The additional classical Lean results and the dependencies of the Boolean reflection proofs appear individually in the log. The offline browser illustrates the reports. The kernel checks run separately.
