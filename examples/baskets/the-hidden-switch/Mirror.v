From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier Direct.
Require Import Switch TwoStates ThirtyOne Sight.
Definition agreesBit := Bool.eqb.
Definition eitherBits (p q:Prop):=p \/ q.

Definition Spin : Seen -> Table :=
fun v i b => choose (agreesBit b (v i)) (classes i) (minusC thirteen (classes i))
.

Definition Aligned : Seen -> Prop :=
fun v => allN (fun i => allN (fun j =>
   implies (ltN i high) (implies (ltN j high)
     (implies (eqN (plusC (classes i) (classes j)) thirteen) (eqB (v i) (v j))))))
.

Definition TwoValues : Table -> Table -> Prop :=
fun f g => allN (fun i => implies (ltN i high)
   (eitherBits (both (eqN (f i off) (g i off)) (eqN (f i lit) (g i lit)))
      (both (eqN (f i off) (g i lit)) (eqN (f i lit) (g i off)))))
.

Definition OrientationLaw : Prop :=
allSeen (fun v => iffP (aware reserve reserve fortyTwo (Spin v)) (Aligned v))
.

Definition RangeLaw : Prop :=
allSeen (fun v => both (Within high fourteen (Spin v))
  (both (Changes high onEvery (Spin v)) (deny (common reserve reserve fortyTwo (Spin v)))))
.

Definition PairLaw : Prop :=
allSeen (fun v => allSeen (fun w => TwoValues (Spin v) (Spin w)))
.

Definition WrongLaw : Prop :=
both (aware reserve reserve fortyTwo (Spin empty))
  (both (deny (aware reserve reserve fortyTwo (Spin (singleton fifteen))))
    (TwoValues (Spin empty) (Spin (singleton fifteen))))
.

Definition InvarianceLaw : Prop :=
allTable (fun f => allTable (fun g =>
  implies (TwoValues f g) (iffP (common reserve reserve fortyTwo f)
    (common reserve reserve fortyTwo g))))
.

Lemma cls i (h:i<43) : classes i<14.
Proof. exact (proj1 (band_law 42 15 15 ltac:(change(1<=15);lia)) i h). Qed.
Lemma in_range i : classes i=if (15<=?i) && (i<=?27) then i-14 else 0.
Proof.
  rewrite convert_class.
  destruct ((15<=?i)&&(i+15<=?42))eqn:x,((15<=?i)&&(i<=?27))eqn:y;
    rewrite ?andb_true_iff,?andb_false_iff,?Nat.leb_le,?Nat.leb_gt in *;lia.
Qed.

Lemma sections (f:Table) : aware reserve reserve 42 f <->
    forall i j, i<43 -> j<43 -> forall b, f i b=f j b -> classes i=classes j.
Proof.
  split.
  - intros ok i j l t b e.
    pose proof (proj1 (tag_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 _) (ok b))as rule.
    destruct (Nat.eq_dec i j)as [d|d]. now subst.
    assert (a:~(15<=i /\ i<=27)).
    { intro h. apply d. exact (rule i j ltac:(change (15<=i /\ i+15<=42);lia) ltac:(unfold leN;lia) e). }
    assert (c:~(15<=j /\ j<=27)).
    { intro h. apply d. symmetry. exact (rule j i ltac:(change (15<=j /\ j+15<=42);lia) ltac:(unfold leN;lia) (eq_sym e)). }
    rewrite (in_range i),(in_range j).
    destruct ((15<=?i)&&(i<=?27))eqn:x,((15<=?j)&&(j<=?27))eqn:y;
      rewrite ?andb_true_iff,?Nat.leb_le in *;lia.
  - intros ok b. apply (proj2 (tag_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 _)).
    intros i j l t eq.
    pose proof (proj1 (tag_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 _)
      (proj2 (rank_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42)))as rule.
    apply (rule i j l t).
    change (15<=i /\ i+15<=42)in l. change(j<=42)in t. exact (ok i j ltac:(lia) ltac:(lia) b eq).
Qed.

Theorem orientation_law : OrientationLaw.
Proof.
  intro v. split.
  - intros ok i j xi yj h. change (classes i+classes j=13)in h. change(v i=v j).
    pose proof (proj1 (sections _) ok i j xi yj false)as impossible.
    unfold Spin,agreesBit,choose,minusC,thirteen in impossible.
    destruct (v i),(v j);cbn [Bool.eqb]in impossible;first [reflexivity|lia].
  - intro together. apply (proj2 (sections _)). intros i j l t b e.
    pose proof (cls i l). pose proof (cls j t).
    assert (eq:classes i+classes j=13->v i=v j) by exact (together i j l t).
    unfold Spin,agreesBit,choose,minusC,thirteen in e.
    destruct (v i),(v j),b;cbn [Bool.eqb]in e;try lia;
    assert (classes i+classes j=13)by lia;specialize(eq ltac:(lia));discriminate.
Qed.
Theorem range_law : RangeLaw.
Proof.
  intro v. split.
  - intros i l b. pose proof (cls i l). change (Spin v i b<14).
    unfold Spin,choose,minusC,thirteen. destruct (agreesBit b (v i));lia.
  - split.
    + intros i l. pose proof (cls i l). change (true=true <-> Spin v i false<>Spin v i true).
      unfold Spin,choose,agreesBit,minusC,thirteen. destruct (v i);cbn [Bool.eqb];intuition lia.
    + intro yes. pose proof (proj1 (common_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 _) yes)as b.
      assert (e:Spin v 0 (v 0)=Spin v 27 (negb (v 27))).
      { unfold Spin,choose,agreesBit. destruct (v 0),(v 27);reflexivity. }
      assert (bad:0=13)by exact (b 0 27 _ _ ltac:(change(0<43);lia)ltac:(change(27<43);lia) e).
      discriminate.
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros v w i _. unfold eitherBits,both,eqN,Spin,choose,agreesBit,off,lit.
  destruct (v i),(w i);cbn [Bool.eqb];auto.
Qed.
Theorem wrong_law : WrongLaw.
Proof.
  split.
  - apply (proj2 (orientation_law empty)). intros i j _ _ _. reflexivity.
  - split. intro good.
    assert (bad:true=false)by exact (proj1 (orientation_law _) good 15 26
       ltac:(change(15<43);lia) ltac:(change(26<43);lia) eq_refl). discriminate.
    apply pair_law.
Qed.
Lemma carries f g (same:TwoValues f g) i (l:i<43) b : exists d,g i b=f i d.
Proof.
  destruct (same i l)as [[a c]|[a c]];destruct b.
  - exists true. exact (eq_sym c).
  - exists false. exact (eq_sym a).
  - exists false. exact (eq_sym a).
  - exists true. exact (eq_sym c).
Qed.
Lemma transport f g (same:TwoValues f g) (good:common reserve reserve 42 f) :
    common reserve reserve 42 g.
Proof.
  destruct good as [read valid]. exists read. intros xs len i top b.
  destruct (carries f g same i ltac:(lia) b)as [d eq]. rewrite eq. exact (valid xs len i top d).
Qed.
Theorem invariance_law : InvarianceLaw.
Proof.
  intros f g same. split. exact (transport f g same).
  apply transport. intros i l. destruct (same i l)as [[a b]|[a b]].
  - left. exact (conj (eq_sym a)(eq_sym b)).
  - right. exact (conj (eq_sym b)(eq_sym a)).
Qed.
