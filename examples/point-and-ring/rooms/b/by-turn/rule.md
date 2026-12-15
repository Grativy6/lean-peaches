# Exactly what independent eligibility requires

[Example](example.md) · [Lean results](Independent.lean) · [Implementation](turns.py)

## The receiver

A table gives each item $i$ a set $f_i$ of local choices under which the item counts. A selector $s$ chooses $s_i$ **independently for each item**. Its active set is $A_f(s)=\{i:s_i\in f_i\}$. The same vocabulary of choices can be used even if different local options have different effects.

Suppose the receiver’s complete answers on an active set $A$ identify exactly a closure $C(A)$. This operation contains $A$, is monotone and is unchanged by a second application. The closure represents every item that can be added without changing the answers. Equality of the answers means equality of these closures.

Let $U_f$ be the items active under every local choice. The canonical response table is
$$
 \widehat f_i=\begin{cases}
 \text{all choices},&i\in C(U_f),\\
 f_i,&\text{otherwise}.
 \end{cases}
$$
The filled entries mean “this answer cannot matter here.” They are not claims of actual supply.

**Theorem.** Two tables have equal canonical responses exactly when they give identical receiver answers on every selector. Each canonical table is the largest pointwise table with those answers.

First, $U_f\subseteq A_f(s)$. Filling the indicated entries adds only items already in $C(A_f(s))$, so applying $C$ gives the original closure. For the reverse direction, fix item $i$ and choice $w$. The answer “$w\in\widehat f_i$” is equivalent to membership of $i$ in the closed output for **every** selector with $s_i=w$. One direction follows by the filling rule. If the answer is false, disable every other item that can be disabled, choosing $w$ at $i$. The active set is exactly $U_f$, and the closed output lacks $i$. This reconstructs each saved entry from the answers. Any other table with those answers is contained in the canonical one.

This proof explains why a global exclusion is different. If the same name must be chosen everywhere, the individual disabling choices may be incompatible.

A merge is also possible directly on saved tables. Union the local response sets and canonicalize again. For every selector the active sets unite, and
$$
 C(C(A)\cup C(B))=C(A\cup B).
$$
The results [read, recover, exact_table, greatest and combine_saved](Independent.lean) check these statements.

## Original clock

For a fixed pressure mask and ignored names, let $P$ be the turns that could settle the question on their own. The answer on $A$ is whether $A\cap P\ne\varnothing$. For any such menu the closure adds $i$ when every test containing $i$ already succeeds. [read_hits](Independent.lean) verifies this equivalence.

For a chain where up to $k$ interval names can be ignored globally, the closure is particularly simple. Add each interval containing more than $k$ strictly shorter **present** intervals. They cannot all be ignored when the long interval could work. Conversely, if a missing interval contains at most $k$, activate exactly its links and ignore every shorter present interval inside. Its addition changes the answer.

With at most one local exclusion and at least two possible contributors, an item backed by at least two people is always active. The remaining responses are absent, or the single name whose exclusion disables that item. Consequently an original-clock report needs only the closure of the always-backed intervals and these simple responses on the rest.

## Corrected clocks

Use the [earlier return-path proof](../scope-change/clock.md). The full corrected-clock answers determine, for every allowed set of ignored names, the relation of reachability by surviving turns. A turn belongs to the closure if it is already supplied or every test where it is unignored already contains a return path between its endpoints. Adding it leaves every reachability relation unchanged. Conversely an isolated pressure jump detects a missing return on the corresponding surviving graph. Monotonicity follows from inclusion of paths. All such turns can be added together by replacing each new edge by an existing path. This also proves idempotence.

Thus use this same path closure on the always-backed turns and save the local responses elsewhere. A turn covered by enough shorter turns on the original clock can remain necessary on a corrected clock.

## Connections to the question map

For any finite positive family of sufficient evidence sets, take all inclusion-minimal sets that meet every sufficient set. These are the blockers. A positive verdict is equivalent to hitting every blocker. Indeed a failed verdict means the missing items meet every sufficient set and contain a minimal blocker. The converse follows because a supplied sufficient set already hits all blockers.

If future additions are permitted, the whole answer family recovers the hit test on each blocker $P$. Add every item outside $P$. All other minimal blockers then have a supplied member. Only the hit on $P$ can still be missing. [future](Independent.lean) proves this principle for antichains of tests. Hence the independent-choice theorem applies to the [question map](../../BOARDS.md) as well as to interval records when the allowed additions have this unrestricted form. The new assignment and any additional facts must be specified by the task.

## If every individual turn can be switched off

Allowing an empty eligible group independently on any item, and a single selected contributor on one chosen item, exposes every original support bit. Activate only that item and its pressure links. The exact number of answer patterns is then $(2^N-1)^m$ for $m$ nonempty source logs and $N$ possible turns. On four links with three contributors this is 1,070,599,167 possibilities. The one-person-per-turn exclusion rule has no such general switch. That difference is why [the prices](six-bits.md) differ.
