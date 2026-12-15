# Can this receiver answer the new question?

[Example](README.md) · [Lean theorem](Retarget.lean) · [Executable reader](reader.py)

## Complete alternatives

An atom means “source $s$ supplied the turn named $e$.” Let $X$ be all possible atoms. A log $A\subseteq X$ must meet every required group in $\mathcal M$, here one group per original contributor. Apart from these requirements, any collection of atoms is allowed. This permits independent copies of the same turn.

An old question specifies a set $P$ of acceptable atoms. The answer is yes exactly when $A\cap P\ne\varnothing$. For example, on the original clock choose eligible sources, live pressure links and the names that are ignored. Accept all atoms from those sources with an unignored turn whose entire interval is live. Let $\mathcal P$ be the menu of old questions.

**Universal test.** A new question of this kind with acceptable set $Q$ can be decoded from the old answers on every valid input precisely when either

1. $Q$ contains an entire required group, so its answer is always yes, or
2. $Q$ is a union of old acceptable sets contained in $Q$.

In the second case use OR. For necessity, suppose both conditions fail. Take an uncovered atom $x\in Q$. The log $X\setminus Q$ meets every required group. Adding just $x$ flips the new answer. Every old question containing $x$ also has an atom outside $Q$, so it already had a yes. These are two valid logs with identical old answers. [Retarget.reusable](Retarget.lean) checks this criterion, including empty groups and arbitrary menus.

## Which groups of people can count?

Suppose all questions in a fixed family of turn tests are available for each stored group of sources. A new group $T$ can reuse those complete views if it is a union of stored groups. Take the union of their reduced lists and reduce again, or pool their existing answers when each alternative is complete. The same principle works with the [return-path summaries](clock.md) if the clock will change.

The group condition is necessary for answering **every** original turn test when there are at least two distinguishable intervals. If $x\in T$ is uncovered, give everyone a turn on link 2 and every outsider a turn on link 1 as well. Compare with the log in which $x$ also supplies link 1. Every stored group containing $x$ contains an outsider, so its complete list already contains that turn. Group $T$ alone sees a difference when only link 1 is live. The logs agree even under every clock on the old groups.

A minimal family for an announced menu of eligible groups keeps exactly those groups that cannot be expressed as unions of strictly smaller groups in the menu. Induction on the group size gives sufficiency. The witness just given proves necessity when selecting whole views from that menu. This counts the views one must be able to reconstruct. Joint encoding can still reduce the bit cost.

In Work’s original policy, every one-person departure and no departure are allowed. The old groups generate the empty group, the full roster and the roster minus any one name. A group missing two or more people and retaining at least one is genuinely new. If arbitrary eligibility is needed, preserve every person’s individual summary and combine the eligible ones. Asking about one person alone recovers each summary, so this is exact.

## A particular saved label

The universal test can fail even when this particular receiver can answer. Let $U$ be every atom **outside all old no sets**. Let $\mathcal Y$ consist of the required groups and the old yes sets. The compatible histories are precisely
$$
 A\subseteq U,\qquad A\cap Y\ne\varnothing\quad(Y\in\mathcal Y).
$$
Check consistency first. For a reachable label $U$ is itself compatible. It is a largest possible log and may include evidence that never existed.

For a new hit test $Q$, a yes is possible exactly when $U$ meets $Q$. A no is possible exactly when $U\setminus Q$ still meets every member of $\mathcal Y$. These two extreme inputs give concrete witnesses. [Retarget.compatible, can_hit and can_miss](Retarget.lean) check the claims. No guessed author is promoted to a fact.

## A changed clock can need several turns

A jump from tick $i$ to $j$ needs a path back, possibly using several contributors. An OR over individual path verdicts can fail. Reverse the turn arrows for calculation. A path from $i$ to $j$ exists exactly when every cut with $i$ inside and $j$ outside has an edge going out. If no path exists, take the set of reachable ticks as a failing cut. Only ticks from $i$ through $j$ can matter.

For each cut take the acceptable atoms $Q$ whose eligible, unignored turns cross it. A known new addition crossing a cut settles that cut immediately. The universal and particular tests above now give two algorithms.

- **For the actual old label**, try the full $U$ to see if a path is possible. To test whether a no is possible, look for one cut with no new crossing on which $U\setminus Q$ is still compatible. In this case a single compatible history fails the whole path test. There is no need to enumerate all original logs. This is [OldReport.outcomes](reader.py).
- **For all old labels**, keep the inclusion-minimal cut tests after removing those satisfied by known additions. The new path answer is recoverable exactly when each of these tests passes the universal test. Sufficiency follows by AND. For necessity, take a failing minimal $Q$ and the two inputs in the universal proof. Every other minimal test has an atom outside $Q$, so both histories meet it. Only $Q$ changes. The same argument works for any finite conjunction of hit tests reduced to inclusion-minimal sets.

With a given nonaffine clock, replace the cut construction by a finite list of minimal sufficient sets of turn atoms for pressure cycles. A return exists if one of these sets is fully present. Equivalently the log must meet every minimal set intersecting all these alternatives. To prove the reverse direction, if no alternative is complete then the missing atoms intersect them all. Reduce that missing set to a minimal one. This is a logical characterization. The number of minimal tests can be large. The executable point-query reader specializes to the affine case.

## How label 122 gives 8,000 compatible histories

After any one departure the reduced pooled log contains exactly the single-link turns 1–1 and 2–2. Each must have at least two of the three sources. The only additional names that can hide are 1–2, 1–3 and 1–4, since they contain both of those shorter turns. Any shortest additional turn outside that list would still be visible.

Each singleton has four possible support sets, all three or any two. Of the 16 assignments, 13 already use every person. For each of those there are $2^9$ assignments of the three hidden turns. For the other three, one person is still empty and must supply at least one hidden turn. Thus
$$
 13\cdot512+3\cdot(512-64)=8000.
$$
After the shift in [the example](README.md), failure means no one supplied 1–2. This leaves $13\cdot64+3\cdot(64-16)=976$ histories. Adding that turn closes the route in all cases. The [direct check](../../EVIDENCE.md) compares the old-label decoder with every one of the 8,000 histories over all 8,624 nonempty-group questions on the seven-clock panel.
