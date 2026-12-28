From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap.

Definition Short : Row -> Prop :=
fun r => both (allN (fun a => implies (has a r) (leN two a))) (leN (high r) four)
.

Definition Size : Row -> nat :=
fun r => addN (hits r two) (addN (hits r three) (hits r four))
.

Definition Visible : nat -> Row -> Prop :=
fun m r => both (eqN (CopyAt two m r) (times two (hits r two)))
  (both (eqN (CopyAt three m r) (times two (hits r three)))
    (both (eqN (CopyAt four m r) (addN (hits r three) (times two (hits r four))))
      (eqN (CopyAt (successor five) m r) (times two (hits r four)))))
.

Definition Turn : nat -> nat -> Row -> Row -> Prop :=
fun a b r t => sameBag (push a r) (push b t)
.

Definition StepTo : Row -> Row -> Prop :=
fun r t => either (Turn two three r t) (Turn four three r t)
.

Definition Shape : Row -> Row -> Prop :=
fun r t => either (sameBag r t) (either (StepTo r t) (StepTo t r))
.

Definition SmallSizeLaw : Prop :=
allRows (fun r => implies (Short r) (eqN (total r) (Size r)))
.

Definition SmallViewLaw : Prop :=
allN (fun m => allRows (fun r => implies (ltN zero m) (implies (Short r) (Visible m r))))
.

Definition CoordinatesLaw : Prop :=
allRows (fun r => allRows (fun t => implies (Short r) (implies (Short t)
   (implies (eqN (hits r two) (hits t two))
    (implies (eqN (hits r three) (hits t three))
     (implies (eqN (hits r four) (hits t four)) (sameBag r t)))))))
.

Lemma short_case a r (h:Short r) (e:In a r) : a=2 \/ a=3 \/ a=4.
Proof.
  assert (lo:2<=a)by exact (proj1 h a e).
  assert (hi:a<=4)by exact (Nat.le_trans _ _ _ (upper _ _ e) (proj2 h)). lia.
Qed.

Lemma short_tail a r (h:Short (a::r)) : Short r.
Proof.
  split;[intros b e;exact (proj1 h b (or_intror e))|].
  apply high_iff. intros b e.
  exact (Nat.le_trans _ _ _ (upper (a::r) _ (or_intror e)) (proj2 h)).
Qed.

Lemma short_head a r (h:Short r) (lo:2<=a) (hi:a<=4) : Short (a::r).
Proof.
  split.
  - intros b [<- | e];[exact lo|exact (proj1 h _ e)].
  - apply high_iff. intros b [<- | e];[exact hi|exact (Nat.le_trans _ _ _ (upper _ _ e) (proj2 h))].
Qed.

Theorem small_size_law : SmallSizeLaw.
Proof.
  intros r h. induction r as [|a t ih];[reflexivity|].
  specialize (ih (short_tail _ _ h)).
  unfold eqN,total,Size,addN,hits,two,three,four in *.
  destruct (short_case _ _ h (in_eq _ _))as [-> | [-> | ->]];cbn [count_occ length];
  repeat match goal with | |- context[if Nat.eq_dec ?x ?y then _ else _] =>
    destruct (Nat.eq_dec x y);try lia end;lia.
Qed.

Theorem small_view_law : SmallViewLaw.
Proof.
  intros m r hm h. change (0<m)in hm.
  assert (s2:Strip true m 2=[m*2;m*2]) by reflexivity.
  assert (s3:Strip true m 3=[m*3;m*4;m*3]) by reflexivity.
  assert (s4:Strip true m 4=[m*4;m*6;m*6;m*4]) by reflexivity.
  induction r as [|a t ih];[repeat split;reflexivity|].
  specialize (ih (short_tail _ _ h)).
  unfold Visible,both,eqN,CopyAt,times,Second,lit,successor,addN,two,three,four,five in *.
  rewrite (eq_refl _ : Sheet true m (a::t)=Strip true m a++Sheet true m t).
  rewrite !hits_app. unfold hits in *.
  destruct (short_case _ _ h (in_eq _ _)) as [-> | [-> | ->]];
    rewrite ?s2,?s3,?s4;cbn [count_occ];repeat split;
    repeat match goal with | |- context[if Nat.eq_dec ?x ?y then _ else _] =>
      destruct (Nat.eq_dec x y);try lia end;lia.
Qed.

Theorem coordinates_law : CoordinatesLaw.
Proof.
  intros r t p q x y z. apply (proj2 (Permutation_count_occ Nat.eq_dec _ _)). intro b.
  assert (b=2 \/ b=3 \/ b=4 \/ (b<>2 /\ b<>3 /\ b<>4)) by lia.
  destruct H as [-> | [-> | [-> | h]]];[exact x|exact y|exact z|].
  assert (u:~In b r) by (intro e;pose proof (short_case _ _ p e);lia).
  assert (v:~In b t) by (intro e;pose proof (short_case _ _ q e);lia).
  exact (eq_trans (hit_none _ _ u) (eq_sym (hit_none _ _ v))).
Qed.
