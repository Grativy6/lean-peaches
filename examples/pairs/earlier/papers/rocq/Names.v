From Stdlib Require Import Arith Bool Lia.
Require Import Columns.

Definition ordered N (v:Head):=
 forall x y z, x<=y -> y<=z -> z<N -> v x=v z -> v x=v y.
Definition edges N (v:Head) : Line :=
 fun i=>(0 <? i) && (i <? N) && negb (v (i-1)=?v i).
Definition rewriteable N k (v:Head) :=
 exists f, legal N k f /\ forall x,x<N -> forall y,y<N -> (label f x=label f y <-> v x=v y).
Lemma edge_iff N v i : edges N v i=true <-> 0<i /\ i<N /\ v(i-1)<>v i.
Proof.
 unfold edges. rewrite !andb_true_iff,!Nat.ltb_lt,negb_true_iff,Nat.eqb_neq. tauto.
Qed.
Lemma read N v x y : ordered N v -> x<=y -> y<N ->
 (label (edges N v) x=label (edges N v) y <-> v x=v y).
Proof.
 intros H L R. rewrite separate by assumption. split.
 - intro B. induction y as [|z IH];[replace x with 0 by lia;auto|].
   destruct (Nat.eq_dec x (S z));[subst;auto|].
   transitivity (v z).
   + apply IH;[lia|lia|]. intros i I P. apply B;lia.
   + destruct (Nat.eq_dec (v z) (v (S z)));[assumption|].
     exfalso. apply (B (S z) ltac:(lia) ltac:(lia)). apply edge_iff.
     replace (S z-1) with z by lia. repeat split;auto;lia.
 - intros E i I J T. apply edge_iff in T as [_ [_ D]]. apply D.
   transitivity (v x);[symmetry|]; eapply H; [| |exact R|exact E| | |exact R|exact E];lia.
Qed.
Theorem rename N k v : 0<k -> k<=N ->
 (rewriteable N k v <-> ordered N v /\ quiet N k v).
Proof.
 intros K B. split.
 - intros [f [L E]]. split.
   + intros x y z X Y Z D. apply (proj1 (E x ltac:(lia) y ltac:(lia))). apply separate;[auto|].
     intros i A C. pose proof (proj2 (E x ltac:(lia) z Z) D) as W.
     apply (proj1 (separate f x z ltac:(lia)) W);lia.
   + intros x X. destruct (quiet_of _ _ _ K B L x X) as [a [w [t [g b]]]].
     exists a. repeat split;try lia. intros y r j. apply (proj1 (E x X y ltac:(lia))). apply b;auto.
 - intros [O H].
   assert (bridge:forall x,x<N -> forall y,y<N ->
     (label (edges N v) x=label (edges N v) y <-> v x=v y)).
   { intros x L y R. destruct (le_ge_dec x y) as [A|A].
     - now apply read.
     - split; intro T; symmetry; [apply (proj1 (read _ _ _ _ O A L))|apply (proj2 (read _ _ _ _ O A L))]; symmetry;assumption. }
   exists (edges N v). split;[|exact bridge]. apply legal_of.
   + intros x X. destruct (H x X) as [a [w [t [g b]]]].
     exists a. repeat split;try lia. intros y r j. apply (proj2 (bridge x X y ltac:(lia))). apply b;auto.
   + intros i T. apply edge_iff in T;lia.
Qed.
