From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Fixpoint oneTest (n:nat) (p:nat -> bool) :=
  match n with 0 => false | S x => oneTest x p || p x end.

Lemma oneTest_sound n p : oneTest n p=true -> exists i,i<n /\ p i=true.
Proof.
  induction n as [|n ih];intro yes;[discriminate|].
  cbn [oneTest] in yes. apply Bool.orb_true_iff in yes. destruct yes as [yes|yes].
  - destruct (ih yes) as [i [h e]]. exists i. split;[lia|exact e].
  - exists n. split;[lia|exact yes].
Qed.

Definition includes t (a b:Mark) := allTests t (fun x => negb (a x) || b x).
Lemma includes_iff t a b : includes t a b=true <-> Sub t a b.
Proof.
  unfold includes. rewrite allTests_iff. unfold Sub,allN,implies,ltN,eqB,lit. split.
  - intros ok x hx e. specialize (ok x hx). rewrite e in ok. exact ok.
  - intros s x hx. destruct (a x) eqn:u;[exact (s x hx u)|reflexivity].
Qed.

Definition sublist (d:Menu) (f:View) : Menu := fun i => d (f i).
Definition retained t k m (d:Menu) r (f:View) (w:Menu) :=
  allTests r (fun i => (f i <? m) &&
    ((size t (w i) <=? k) &&
    (includes t (w i) (Support d (f i)) &&
      allTests r (fun j => sameN i j || negb (includes t (w i) (Support d (f j))))))).
Definition complete t k m (d:Menu) r (f:View) :=
  allTests m (fun j => allTests (Ways t k) (fun b =>
    oneTest r (fun i => includes t (Trim t k d j b) (Support d (f i))))).

Definition Report t k m (d:Menu) r (f:View) (w:Menu) :=
  Fits r m f /\ Same t k m d r (sublist d f) /\ Irreducible t k r (sublist d f) /\
    forall i,i<r -> size t (w i)<=k /\ Sole t r (sublist d f) i (w i).

Theorem certify t k m d r f w (a:retained t k m d r f w=true) (b:complete t k m d r f=true) :
    Report t k m d r f w.
Proof.
  unfold retained in a. rewrite allTests_iff in a.
  assert (good:Fits r m f).
  { intros i hi. apply Nat.ltb_lt. exact (proj1 (proj1 (Bool.andb_true_iff _ _) (a i hi))). }
  assert (sole:forall i,i<r -> size t (w i)<=k /\ Sole t r (sublist d f) i (w i)).
  { intros i hi. specialize (a i hi). repeat rewrite Bool.andb_true_iff in a.
    destruct a as [_ [small [mine other]]]. split;[apply Nat.leb_le;assumption|].
    split;[apply includes_iff;exact mine|]. intros j hj yes.
    rewrite allTests_iff in other. specialize (other j hj). rename other into v.
    rewrite (proj2 (includes_iff t (w i) (Support d (f j))) yes) in v.
    rewrite Bool.orb_false_r in v. apply Nat.eqb_eq. exact v. }
  split;[exact good|]. split.
  - intros u small. split.
    + intros [j [hj matches]]. destruct (spread_law t k u small) as [c [hc p]].
      pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) b j hj) c hc) as y.
      destruct (oneTest_sound _ _ y) as [i [hi hit]]. exists i. split;[exact hi|].
      intros x hx on. apply (proj1 (includes_iff _ _ _) hit x hx).
      apply Bool.andb_true_iff. exact (conj (p x hx on) (matches x hx on)).
    + intros [i [hi pass]]. exists (f i). exact (conj (good _ hi) pass).
  - split;[intros i hi;exists (w i);exact (sole i hi)|exact sole].
Qed.

Definition source0 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition retained0 (i : nat) : nat := nth i [0;1;2] 0.
Definition marks0 (i x : nat) : bool := nth x (nth i [[false;true;false;false];[false;false;true;false];[false;false;false;true]] []) false.
Theorem report_0 : Report 4 1 4 source0 3 retained0 marks0.
Proof. exact (certify 4 1 4 source0 3 retained0 marks0 eq_refl eq_refl). Qed.

Definition source1 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition retained1 (i : nat) : nat := nth i [2;3] 0.
Definition marks1 (i x : nat) : bool := nth x (nth i [[true;false;false;false];[false;true;false;false]] []) false.
Theorem report_1 : Report 4 1 4 source1 2 retained1 marks1.
Proof. exact (certify 4 1 4 source1 2 retained1 marks1 eq_refl eq_refl). Qed.

Definition source2 (i x : nat) : bool := nth x (nth i [[false;false;false;false];[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true];[true;false;true;false];[true;true;false;false]] []) false.
Definition retained2 (i : nat) : nat := nth i [1;2;3;4;5;6] 0.
Definition marks2 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;true;false];[true;false;false;true];[false;true;true;false];[false;true;false;true];[false;false;true;true]] []) false.
Theorem report_2 : Report 4 2 7 source2 6 retained2 marks2.
Proof. exact (certify 4 2 7 source2 6 retained2 marks2 eq_refl eq_refl). Qed.

Definition source3 (i x : nat) : bool := nth x (nth i [[false;false;false;false];[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true];[true;false;true;false];[true;true;false;false]] []) false.
Definition retained3 (i : nat) : nat := nth i [0] 0.
Definition marks3 (i x : nat) : bool := nth x (nth i [[false;false;false;false]] []) false.
Theorem report_3 : Report 4 2 7 source3 1 retained3 marks3.
Proof. exact (certify 4 2 7 source3 1 retained3 marks3 eq_refl eq_refl). Qed.

Definition source4 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition retained4 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition marks4 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[true;false;true;false];[false;false;false;true];[false;true;true;false]] []) false.
Theorem report_4 : Report 4 2 4 source4 4 retained4 marks4.
Proof. exact (certify 4 2 4 source4 4 retained4 marks4 eq_refl eq_refl). Qed.

Definition source5 (i x : nat) : bool := nth x (nth i [[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition retained5 (i : nat) : nat := nth i [0;1;2] 0.
Definition marks5 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[false;false;true]] []) false.
Theorem report_5 : Report 3 1 3 source5 3 retained5 marks5.
Proof. exact (certify 3 1 3 source5 3 retained5 marks5 eq_refl eq_refl). Qed.

Definition source6 (i x : nat) : bool := nth x (nth i [] []) false.
Definition retained6 (i : nat) : nat := nth i [] 0.
Definition marks6 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem report_6 : Report 0 0 0 source6 0 retained6 marks6.
Proof. exact (certify 0 0 0 source6 0 retained6 marks6 eq_refl eq_refl). Qed.

Definition source7 (i x : nat) : bool := nth x (nth i [[];[]] []) false.
Definition retained7 (i : nat) : nat := nth i [1] 0.
Definition marks7 (i x : nat) : bool := nth x (nth i [[]] []) false.
Theorem report_7 : Report 0 7 2 source7 1 retained7 marks7.
Proof. exact (certify 0 7 2 source7 1 retained7 marks7 eq_refl eq_refl). Qed.

Definition source8 (i x : nat) : bool := nth x (nth i [[false;true];[true;false];[true;true]] []) false.
Definition retained8 (i : nat) : nat := nth i [1] 0.
Definition marks8 (i x : nat) : bool := nth x (nth i [[false;false]] []) false.
Theorem report_8 : Report 2 0 3 source8 1 retained8 marks8.
Proof. exact (certify 2 0 3 source8 1 retained8 marks8 eq_refl eq_refl). Qed.

Definition source9 (i x : nat) : bool := nth x (nth i [[false;true];[true;false];[true;true]] []) false.
Definition retained9 (i : nat) : nat := nth i [0;1] 0.
Definition marks9 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Theorem report_9 : Report 2 3 3 source9 2 retained9 marks9.
Proof. exact (certify 2 3 3 source9 2 retained9 marks9 eq_refl eq_refl). Qed.

Definition source10 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false];[false;true;false;false;false];[false;false;true;false;false];[false;false;false;true;false];[false;false;false;false;true]] []) false.
Definition retained10 (i : nat) : nat := nth i [2;3;4] 0.
Definition marks10 (i x : nat) : bool := nth x (nth i [[false;false;false;true;true];[false;false;true;false;true];[false;false;true;true;false]] []) false.
Theorem report_10 : Report 5 2 5 source10 3 retained10 marks10.
Proof. exact (certify 5 2 5 source10 3 retained10 marks10 eq_refl eq_refl). Qed.
