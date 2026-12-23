# What can one bit tell the next reader?

[Overview](README.md) · [Reader](index.html) · [Replay](MAP.md)

## 1. The first possible question

For $n$ labeled runs and an allowance $k$, put $S_k(n)=\sum_{i=0}^k\binom ni$. For $n>k$ we need to name one more outcome for overflow. This costs another bit exactly when $S_k(n)$ is a power of two. We call that a hit, or ring a bell. Let $k>0$.

We will use two previous results included in the proof inputs. The first hit is $2k+1$, by complementary pairing. Every later hit is at least $3k+4$, by the earlier middle-block argument. We need no assumption that a last hit exists.

The starting row x is private. The receiver knows a lower bound L and some public observation of x. The sender also chooses one of s private labels. For **every** $t\ge0$ the receiver must say whether $x+t$ is a hit. The same private label must work for all t. Answers may be computed after inspecting the allowed public samples. Saying no forever would fail the halfway test.

## 2. A price that is also a stopping rule

Suppose two public observations agree exactly when their starting positions agree modulo D, for $D>0$. [PublicPhase](PublicPhase.lean) gives an exact test. With $s+1$ private labels, prediction from any $x\ge L$ is possible exactly when

$$\text{there is no hit at or beyond }L+sD.$$

**Why can two live schedules never coincide?** Suppose $x<y$ produce identical future bells and a hit n still lies ahead of x. Writing $d=y-x$, equality of the schedules produces hits $n+cd$ for every nonnegative c. At n let $S_k(n)=2^b$. At precision $b+1$ the legal count repeats modulo $2^{b+1}$ with period $P=2^{\lfloor\log_2 k\rfloor+b+1}$. Thus $S_k(n+Pd)$ is still congruent to $2^b$ modulo $2^{b+1}$. It is strictly larger since k is positive. Every larger power of two is zero modulo that modulus. This contradiction is [NoEcho](NoEcho.lean).

**Lower bound.** If a hit occurs at or beyond $L+sD$, start at $L,L+D,\ldots,L+(s+1)D$. Each earlier member of any pair still has that hit ahead. The schedules must all differ despite identical public observations. There are $s+2$ starts.

**Upper bound.** If there is no such hit, save the smaller of s and $\lfloor(x-L)/D\rfloor$. Below s the quotient and public phase recover x. Label s means silence.

## 3. Predicting the future versus proving uniqueness

Now take $L=k+1$, the first row where any violation can occur. For an entire parity trace, the earlier exact period theorem gives $D=2^{\lfloor\log_2 k\rfloor+1}$, so $k<D\le2k$. With one private bit the cutoff $L+D$ lies strictly above $2k+1$ and no higher than $3k+4$. Every later hit would break that cutoff. Thus one private bit suffices **exactly when halfway is the only hit**. With no private bit the guaranteed halfway hit already breaks the cutoff.

For an empty public observation, $D=1$. Through halfway there are $k+1$ distinct live schedules, plus silence. The least binary capacity large enough for $k+2$ states lies between $k+2$ and $2(k+2)-1$. Even after rounding, the associated cutoff lies strictly above $2k+1$ and at most $3k+4$. [Only](Only.lean) proves the same equivalence.

Consider any display derived from the parity trace before the note arrives, including a fixed set of queries or an adaptive decision tree. [Inspection](Inspection.lean) gives a useful criterion. The display and one private bit work exactly when the halfway hit is unique **and** the display distinguishes all starts $k+1$ through $2k+1$.

* More public information could always simulate the display, so uniqueness is necessary. If two live starts shared the same display, take the later one a further D steps along. All three displays agree. Every earlier member of any pair still has the halfway hit ahead. Three schedules need more than a bit.
* Conversely, let the bit say whether the starting row is at or before halfway. A late start gives silence. For a live start and $0\le t\le k$, compare the observed display to the display at $2k+1-t$. Equality means the bell rings at t. All larger t give silence.

## 4. Why exactly k consecutive readings?

The earlier finite-difference window theorem gives the full parity record from its first k entries. [Consecutive](Consecutive.lean) proves that even one fewer cannot work with one private bit.

At rows 1 and 2 the first $k-1$ count parities agree since the counts there are positive powers of two. Move both starts into the live interval.

- If $D<2k$, move each by D. Periodicity preserves the agreement and both starts are live.
- If $D=2k$, then k is a power of two. The earlier pulse identity shows that shifting by k adds 1 modulo two to every parity reading. The two records still agree for their first $k-1$ entries, this time starting at $k+1$ and $k+2$.

The criterion in Section 3 finishes necessity. In particular, even if we choose an arbitrary meaning for the private bit, the price for a consecutive prefix remains k when the hit is unique.

## 5. Fourteen swaps with gaps between observations

The previous all-row theorem gives 29 as the only hit for fourteen swaps. It is imported in [AllFour](AllFour.lean). Label starts $15+i$ by $i=0,\ldots,14$. Their phases are i modulo 16. A later copy of each phase exists in silence. The meter reads one at offset t exactly when $i+t$ is 0 or 1 modulo 16, by the period theorem and a single period of direct arithmetic.

A fixed selection of s offsets makes fifteen live binary words of length s. At most two ones appear per column. If the words differ, at most one word has weight zero, and at most s have weight one. All others require at least two ones. Hence

$$30-(2+s)\le \text{total ones}\le 2s,\qquad 10\le s.$$

[Incidence](Incidence.lean) proves the general counting statement. [TenSamples](TenSamples.lean) checks the columns for all offsets and the following ten working positions, numbered from zero.

$$0,1,\quad 3,4,\quad 6,7,\quad 9,10,\quad 12,13.$$

## 6. Choosing a question after hearing the last answer

Fix a depth-d binary decision tree. Among a set of live starts that the tree distinguishes, at most two answer yes to the first question. The no branch has depth $d-1$. At depth zero at most one start remains. At depth one the two leaves hold at most two. Induction gives capacity $\max(1,2d)$. Fifteen live starts therefore need eight queries. The lower bound permits arbitrary offsets on each path.

For the upper bound ask about offsets 0, 3, 5, 7, 9, 11, 13 in sequence. These test seven disjoint pairs of live starts. At the first yes, the next offset splits the pair. Seven misses leave only phase 2 among live starts. The extra flag separates silence. The checked tree uses a final query at 15 on the all-no path and can pad shorter paths with ignored repeated questions. This fixes a common depth. The reader stops after the useful part of a successful pair test.

## 7. The note arrives first

Now the bit can choose one of two trees. For any live row i the silent copy sixteen rows later must get the opposite bit. Giving both the same bit would send them down the same path with incompatible answers. Each live row assigned to a tree must therefore be distinguished there from **each of the other fourteen live phases**. For a phase assigned to the other tree, use its silent copy.

At depth four a tree distinguishes at most eight such phases. Even if all live rows chose one tree, that would fall short. Otherwise each tree also has to accommodate one phase belonging to the other tree, leaving room for at most seven live starts per tree. Together they account for at most fourteen. [Early](Early.lean) proves the lower bound for arbitrary bit assignments.

Split the sixteen phases into 0–7 and 8–15. A live row sends the index of its own group. A late row sends the index of the opposite group.

| Note | Offsets tested | Phase pairs in order |
| --- | --- | --- |
| 0 | 0, 10, 12, 14 | 0–1, 6–7, 4–5, 2–3 |
| 1 | 2, 4, 6, 8 | 14–15, 12–13, 10–11, 8–9 |

Ask at most four pair questions. A yes earns one follow-up at the next offset, which tells which member of the pair it was. Four misses mean silence. The absent live phase 15 causes no problem. The receiver never has to identify the specific late starting row.

[Routes](Routes.lean) checks both trees and the note rule at every starting row. [Meaning](Meaning.lean) gives the control. Require the early bit to say only whether we are at or before 29, and every live row goes to one tree. The price is eight again.

## Unresolved

The parity criterion restates the all-run uniqueness question for each k. At k = 16 a universally correct one-bit decoder for the sixteen-reading prefix would prove that 33 is the only hit. A decoder checked on a bounded sample cannot establish that conclusion.
