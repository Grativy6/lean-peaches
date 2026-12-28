From Stdlib Require Import Arith Lia Bool List.
Require Import Bell Covers Runs Transport Embed Fold.
Import ListNotations.

Definition neighbors n p i j :=
 inPlay n p i /\ inPlay n p j /\ i<j /\ forall x,inPlay n p x -> i<x -> j<=x.
Definition ends n p i j :=
 inPlay n p i /\ inPlay n p j /\ forall x,inPlay n p x -> i<=x<=j.

Lemma mono n p l b a f i j : Runs n p l b a f ->
 inPlay n p i -> inPlay n p j -> i<=j -> f i<=f j.
Proof.
 intros [_ H] X Y L. pose proof (proj1 (H _ X)) as J.
 pose proof (proj2 (proj2 (H _ X)) _ J).
 pose proof (proj2 (proj2 (H _ Y)) _ J). lia.
Qed.
Theorem step_count n p l b a f i j : Runs n p l b a f -> neighbors n p i j ->
 f j=f i+(j-i) mod 2.
Proof.
 intros H [X [Y [L next]]].
 pose proof (mono _ _ _ _ _ _ _ _ H X Y ltac:(lia)).
 pose proof (proj2 H _ X) as [W [C T]]. pose proof (proj2 H _ Y) as [R [D U]].
 assert (f j<=f i+1).
 { destruct (lt_dec (f i+1) (f j)) as [E|E];[|lia].
   assert (K:f i+1<l) by lia.
   destruct (proj1 H _ K) as [P V].
   specialize (T _ K).
   pose proof (mono _ _ _ _ _ _ _ _ H Y P (next _ P ltac:(lia)));lia. }
 par i;par j;par (b+f i);par (b+f j);par (j-i);lia.
Qed.
Theorem closing n p l b a f i j : n mod 2=1 -> Runs n p l b a f -> ends n p i j ->
 f i=0 /\ turns l=f j+(n+i-j) mod 2.
Proof.
 intros O H [X [Y C]].
 destruct (proj2 H _ X) as [L [T _]],(proj2 H _ Y) as [R [U _]].
 destruct (proj1 H 0 ltac:(lia)) as [W D], (proj1 H (l-1) ltac:(lia)) as [V B].
 pose proof (mono _ _ _ _ _ _ _ _ H X W (proj1 (C _ W))).
 pose proof (mono _ _ _ _ _ _ _ _ H V Y (proj2 (C _ V))).
 unfold inPlay in Y. unfold turns.
 par n;par i;par j;par (b+f i);par (b+f j);par (n+i-j);par l.
 destruct (Nat.eqb_spec (l mod 2) 1);lia.
Qed.

Lemma empty n p q : ~(exists i,inPlay n p i) ->
 adaptive n (live n p) q /\ fixed n (live n p) q.
Proof.
 intro H. split.
 - exists leaf. split;[cbn;lia|intros u v U;exfalso;apply H;exists (cut u-1);now apply location].
 - exists []. split;[cbn;lia|intros u v U;exfalso;apply H;exists (cut u-1);now apply location].
Qed.
Theorem all_costs n p r q : Size n p r ->
 (adaptive n (live n p) q <-> 2*r<=2^q) /\ (fixed n (live n p) q <-> r<=q).
Proof.
 intro S. destruct S as [l [b [a [f [H ->]]]]].
 destruct (Nat.eq_dec l 0) as [Z|P].
 - subst l. assert (none:~exists i,inPlay n p i).
   { intros [i I]. pose proof (proj1 (proj2 H i I));lia. }
   destruct (empty n p q none) as [X Y]. change (turns 0) with 0. intuition lia.
 - apply costs; [exists l,b,a,f;auto|exists (a 0);apply (proj1 H);lia].
Qed.
Theorem only_size n p r s : Size n p r -> Size n p s -> r=s.
Proof.
 intros X Y.
 pose proof (proj1 (proj2 (all_costs _ _ _ r Y)) (proj2 (proj2 (all_costs _ _ _ r X)) (Nat.le_refl r))).
 pose proof (proj1 (proj2 (all_costs _ _ _ s X)) (proj2 (proj2 (all_costs _ _ _ s Y)) (Nat.le_refl s))).
 lia.
Qed.
Theorem one_book n p s : (exists i,inPlay n p i) ->
 (Private n s (inPlay n p) <-> ~adaptive n (live n p) 1).
Proof.
 intros [i I]. destruct (scan n p) as [l [b [a [f H]]]].
 assert (S:Size n p (turns l)) by (exists l,b,a,f;auto).
 pose proof (proj1 (proj2 H i I)). pose proof (odd l ltac:(lia)).
 rewrite (privacy _ _ _ s S ltac:(unfold inPlay in I;lia)),(proj1 (all_costs _ _ _ 1 S)).
 par (turns l);cbn [Nat.pow];lia.
Qed.
