(* The decision at 7 can be made before inspecting the other joins.
   Every rank comparison is taken on labels in the periodic reader. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
Require Import Track Edges Orders Usage.
Import ListNotations.

Definition rank a := if a<=?2 then 17-a else 34-a.
Definition choose a b :=
   if a=?3 then b=?1 else if b=?3 then negb (a=?1) else (rank a <? rank b).

Lemma appears s a (V:valid s) (L:a<17) :
    exists i,i<=16 /\ tag s i=a.
Proof.
  assert (I:In a (ledger s)).
  { apply count_occ_In with (eq_dec:=Nat.eq_dec).
    rewrite (proj1 (full s) V a L). lia. }
  apply in_map_iff in I as (i&P&J). apply in_seq in J. exists i. split;[lia|exact P].
Qed.

Lemma residue s i (X:track (mark s)) (I:i<=16) :
  mark s i<=48 /\ tag s i=(17-mark s i mod 17) mod 17.
Proof. pose proof (bounds _ _ X I). split;[lia|symmetry;apply recover]. Qed.
Lemma small x : x<=48 ->
   let d:=(17-x mod 17) mod 17 in
    (d=1 -> x=16 \/ x=33) /\
    (d=2 -> x=15 \/ x=32) /\
    (14<=x<=30 -> (d=3 <-> x=14)) /\
    (16<=x<=32 -> (d=3 <-> x=31)) /\
    (15<=x<=31 -> rank d=x).
Proof.
  intros X d. set (r:=x mod 17) in *.
  pose proof (Nat.mod_upper_bound x 17 ltac:(lia));fold r in H.
  pose proof (Nat.div_mod x 17 ltac:(lia));fold r in H0.
  assert (U:r=0 /\ d=0 \/ 0<r /\ d=17-r).
  { unfold d. destruct (Nat.eq_dec r 0) as [->|N].
    - left;split;reflexivity.
    - right;split;[lia|apply Nat.mod_small;lia]. }
  unfold rank. destruct (Nat.leb_spec d 2);lia.
Qed.
Lemma separated x (X:track x) i j (I:i<=16) (J:j<=16) :
   x i+1 <> x j.
Proof.
  destruct X as (_&F&_). destruct (lt_dec i j).
  - pose proof (F i j ltac:(lia));lia.
  - pose proof (F j i ltac:(lia));lia.
Qed.
Local Opaque mark start.
Lemma shapes s (V:valid s) (H:high s) :
  let a:=tag s 7 in let b:=tag s 8 in
  (a=3 -> b=1) /\ (b=3 -> a<>1) /\ (a<>3 -> rank a+2<=rank b).
Proof.
  intros a b. pose proof (path _ V H) as X.
  pose proof (bounds _ 7 X ltac:(lia)) as L. pose proof (bounds _ 8 X ltac:(lia)) as R.
  destruct (residue _ 7 X ltac:(lia)) as [J P],(residue _ 8 X ltac:(lia)) as [K Q].
  pose proof (small _ J) as S7. pose proof (small _ K) as S8.
  fold a in P. fold b in Q. rewrite <-P in S7. rewrite <-Q in S8.
  cbn zeta in S7,S8.
  destruct S7 as (A1&_&A3&_&A7). destruct S8 as (_&_&_&B3&B8).
  specialize (A3 L). specialize (B3 R).
  clear P Q.
  destruct (appears s 1 V ltac:(lia)) as (i&I&Y).
  destruct (appears s 2 V ltac:(lia)) as (j&U&Z).
  destruct (residue _ _ X I) as [G G1],(residue _ _ X U) as [F F1].
  assert (O:mark s i=16 \/ mark s i=33) by (apply (proj1 (small _ G));lia).
  assert (D:mark s j=15 \/ mark s j=32) by (apply (proj1 (proj2 (small _ F)));lia).
  pose proof (proj1 (proj2 X)) as B.
  pose proof (B 7 8 ltac:(lia)) as A.
  assert (M:mark s 8<>32).
  { intro E. pose proof (B 8 9 ltac:(lia)).
    pose proof (bounds _ 9 X ltac:(lia)).
    assert (T:mark s 9=34) by lia.
    pose proof (proj1 (proj2 (proj2 X)) 0 9 ltac:(lia)) as N.
    rewrite (proj1 X),T in N. now apply N. }
  split;[|split].
  - intro a3. apply A3 in a3. clear A1 A3 B3 A7 B8.
    pose proof (separated _ X 7 j ltac:(lia) U). pose proof (separated _ X j i U I).
    assert (C:mark s i=16) by lia. clear O D.
    assert (G8:i=8).
    { destruct (le_dec i 7).
      + pose proof (B i 7 ltac:(lia));lia.
      + destruct (le_dec 9 i);[pose proof (B 7 i ltac:(lia));lia|lia]. }
    subst i;exact Y.
  - intros b3 a1. apply B3 in b3. apply A1 in a1. clear A3 B3 A7 B8.
    pose proof (separated _ X j 7 U ltac:(lia)).
    pose proof (separated _ X 8 j ltac:(lia));lia.
  - intro N. clear A1 B3 D O. rewrite A7,B8 by lia. lia.
Qed.

Lemma detects s (V:valid s) (H:high s) : choose (tag s 7) (tag s 8)=true.
Proof.
  destruct (shapes _ V H) as [A [B C]]. unfold choose.
  destruct (Nat.eqb_spec (tag s 7) 3) as [X|X].
  - now apply Nat.eqb_eq,A.
  - destruct (Nat.eqb_spec (tag s 8) 3) as [Y|Y].
    + apply Bool.negb_true_iff,Nat.eqb_neq. now apply B.
    + apply Nat.ltb_lt. specialize (C X);lia.
Qed.
Lemma asymmetric a b : choose a b=true -> choose b a=false.
Proof.
  unfold choose. destruct (Nat.eqb_spec a 3), (Nat.eqb_spec b 3);
    rewrite ?Bool.negb_true_iff,?Bool.negb_false_iff,?Nat.eqb_eq,?Nat.eqb_neq,?Nat.ltb_lt,?Nat.ltb_ge;lia.
Qed.

Definition Rule := nat->nat->bool.
Definition decision (s:Plan) t (r:Rule) := if r (tag s t) (tag s (S t)) then swap s t else s.
Definition works t (r:Rule) := forall s,valid s -> accepts (decision s t r) 512.
Lemma fits s (V:valid s) : accepts s 512 <-> ~high s.
Proof. rewrite optimum by (now apply allowed). unfold high. lia. Qed.

Theorem ready : works 7 choose.
Proof.
  intros s V. unfold decision. destruct (choose (tag s 7) (tag s 8)) eqn:C.
  - pose proof (preserved s 7 ltac:(unfold neighbor;lia) V) as U. apply (fits _ U).
    intro B. pose proof (detects _ U B) as D.
    destruct (exchange s 7 ltac:(unfold neighbor;lia)) as (Q&W&_).
    change (choose (tag (swap s 7) 7) (tag (swap s 7) 8)=true) in D.
    rewrite <-W,<-Q,(asymmetric _ _ C) in D. discriminate.
  - apply (fits _ V). intro H. rewrite (detects _ V H) in C. discriminate.
Qed.
Theorem forced t r s (W:works t r) (T:neighbor t) (V:valid s) (H:high s) :
  r (tag s t) (tag s (S t))=true /\ r (tag s (S t)) (tag s t)=false.
Proof.
  pose proof (W s V) as I.
  pose proof (preserved _ _ T V) as U. pose proof (W _ U) as J.
  unfold decision in I,J. destruct (exchange s t T) as (A&B&_).
  rewrite <-A,<-B in J.
  split.
  - destruct (r (tag s t) (tag s (S t)));[reflexivity|].
    exfalso. apply (proj1 (fits s V) I). exact H.
  - destruct (r (tag s (S t)) (tag s t));[|reflexivity].
    assert (Z:same (swap (swap s t) t) s).
    { intros i L. now rewrite !swapped,involution by assumption. }
    apply (proj1 (fits _ (preserved _ _ T U))) in J. exfalso. apply J.
    unfold high. now rewrite (same_price _ _ Z).
Qed.

Definition plan (xs:list nat) : Plan := fun i=>nth (i-1) xs 0.
Definition a31 := descending.
Definition a15 := plan [15;13;11;9;7;3;1;5;2;16;14;12;10;8;6;4].
Definition a53 := plan [2;15;13;11;9;7;5;3;1;16;14;12;10;8;6;4].
Definition a14 := plan [15;13;11;9;7;5;3;1;4;2;16;14;12;10;8;6].
Definition a41 := plan [14;12;10;8;6;2;16;4;1;15;13;11;9;7;5;3].

Definition example s := valid s /\ high s.
Lemma samples : example a31 /\ example a15 /\ example a53 /\ example a14 /\ example a41.
Proof.
  unfold example. repeat apply conj; first [ apply checked;vm_compute;reflexivity | apply Nat.ltb_lt;vm_compute;reflexivity ].
Qed.
Lemma unavoidable t r (W:works t r) (T:neighbor t) : reliable t.
Proof.
  intros s V H. specialize (W s V). unfold decision in W.
  destruct (r (tag s t) (tag s (S t)));[assumption|].
  exfalso. exact (proj1 (fits s V) W H).
Qed.

Theorem forced_cycle r (W:works 7 r) :
  r 3 1=true /\ r 1 5=true /\ r 5 3=true /\
  r 1 3=false /\ r 5 1=false /\ r 3 5=false.
Proof.
  assert (T:neighbor 7) by (unfold neighbor;lia).
  destruct samples as ([V1 H1]&[V2 H2]&[V3 H3]&_).
  destruct (forced _ _ _ W T V1 H1) as [p q].
  destruct (forced _ _ _ W T V2 H2) as [u v].
  destruct (forced _ _ _ W T V3 H3) as [x y].
  exact (conj p (conj u (conj x (conj q (conj v y))))).
Qed.
Theorem unique t (T:neighbor t) : (exists r,works t r) <-> t=7.
Proof.
  split;[|intros ->;exists choose;exact ready].
  intros [r W]. destruct (proj1 (central t T) (unavoidable t r W T)) as [E|E];[exact E|].
  subst t. destruct samples as (_&_&_&[V4 H4]&[V5 H5]).
  assert (P:r 1 4=true) by exact (proj1 (forced _ _ _ W T V4 H4)).
  assert (N:r 1 4=false) by exact (proj2 (forced _ _ _ W T V5 H5)).
  congruence.
Qed.

Definition decidesOne t i (rule:nat->bool) :=
   forall s,valid s->accepts (if rule (tag s i) then swap s t else s) 512.
Theorem not_single i r : ~decidesOne 7 i r.
Proof.
  intro W. destruct (Nat.eq_dec i 7) as [E|L].
  - subst i. pose proof (forced_cycle (fun x _=>r x) W) as (a&b&c&d&e&f). congruence.
  - destruct (Nat.eq_dec i 8) as [E|R].
    + subst i. pose proof (forced_cycle (fun _ y=>r y) W) as (a&b&c&d&e&f). congruence.
    + destruct samples as ([V H]&_).
      assert (T:neighbor 7) by (unfold neighbor;lia).
      pose proof (W _ V) as A. pose proof (preserved _ _ T V) as U.
      pose proof (W _ U) as B. rewrite (swapped _ _ _ T),fixed in B by assumption.
      destruct (r (tag a31 i)).
      * assert (Z:same (swap (swap a31 7) 7) a31).
        { intros j J. now rewrite !swapped,involution by assumption. }
        apply (proj1 (fits _ (preserved _ _ T U))) in B. apply B.
        unfold high. now rewrite (same_price _ _ Z).
      * exact (proj1 (fits _ V) A H).
Qed.
