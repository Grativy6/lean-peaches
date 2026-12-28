From Stdlib Require Import Arith Bool Lia.
Require Import Columns Counting Edition.
Definition anchored N k (f:Line) := forall i,f i=true -> k<=i /\ i+k<=N.
Definition density k q f := forall a, marks f a k<=q.
Definition assemble N k q (f:Line) :=
 exists p, valid N k q p /\ forall i, combine p q i=f i.
Definition cycle q (f:Line) : Press := fun j i=> f i && (marks f 0 i mod q=?j).
Lemma before_after f i j : i<j -> f i=true -> marks f 0 i<marks f 0 j.
Proof.
 intros L H. pose proof (cat f 0 (i+1) (j-(i+1))) as T.
 replace (i+1+(j-(i+1))) with j in T by lia.
 rewrite Nat.add_1_r in T. cbn [marks Nat.add] in T. rewrite H in T. lia.
Qed.
Lemma cycle_ok N k q f : anchored N k f -> density k q f ->
 valid N k q (cycle q f).
Proof.
 intros H B c _. split.
 - intros i E. unfold cycle in E. apply andb_true_iff in E. apply H. tauto.
 - intros i j L X Y. unfold cycle in X,Y. rewrite !andb_true_iff,!Nat.eqb_eq in X,Y.
   pose proof (spaced _ _ q (before_after _ _ _ L (proj1 X)) ltac:(lia)).
   destruct (le_lt_dec (i+k) j) as [Z|Z];[assumption|].
   pose proof (before_after _ _ _ Z (proj1 Y)) as D.
   rewrite (cat f 0 i k),Nat.add_0_l in D. specialize (B i). lia.
Qed.
Theorem density_iff N k q f : 0<k ->
 (assemble N k q f <-> anchored N k f /\ density k q f).
Proof.
 intro K. split.
 - intros [p [V E]]. split.
   + intros i T. rewrite <-E in T. exact (frame _ _ _ _ V i T).
   + intro a.
     assert (same:forall n, marks f a n=marks (combine p q) a n).
     { induction n; [reflexivity|cbn [marks];rewrite IHn,E;auto]. }
     rewrite same. pose proof (block _ _ _ _ a k V ltac:(lia));lia.
 - intros [H B]. exists (cycle q f). split;[now apply cycle_ok|].
   intro i. destruct (f i) eqn:T.
   + pose proof (before_after f i (i+k) ltac:(lia) T) as D.
     rewrite (cat f 0 i k),Nat.add_0_l in D. specialize (B i).
     apply appeared. exists (marks f 0 i mod q).
     split;[apply Nat.mod_upper_bound;lia|]. unfold cycle. rewrite T,Nat.eqb_refl;auto.
   + destruct (combine (cycle q f) q i) eqn:E;[|reflexivity].
     apply appeared in E as [j [_ J]]. unfold cycle in J. rewrite T in J. discriminate.
Qed.
