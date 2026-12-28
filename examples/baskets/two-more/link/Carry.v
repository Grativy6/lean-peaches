From Stdlib Require Import Arith Lia.
Require Import RunNames LineItems.
Require PictureDay TwoMore.

Definition CarryLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => iffP
  (TwoMore.Occurs (successor n) a b zero)
  (both (PictureDay.Possible n a b) (eqN (b (successor (successor n))) zero)))))
.

Theorem row_before n s i (h:i<=n) : TwoMore.Pad (S n) s i=s i.
Proof. unfold TwoMore.Pad,choose,sameN. rewrite (proj2 (Nat.eqb_neq i (S n)) (ltac:(lia))). reflexivity. Qed.

Theorem row_end n s : TwoMore.Pad n s n=0.
Proof. unfold TwoMore.Pad,choose,sameN. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem sum_empty n f : TwoMore.accMass f n=0 <-> forall i,i<n -> f i=0.
Proof.
  induction n as [|n ih].
  - cbn. split;intros;lia.
  - cbn [TwoMore.accMass]. split.
    + intros h i hi. destruct (Nat.eq_dec i n) as [->|ne];[lia|].
      apply (proj1 ih);lia.
    + intro w. pose proof (w n (ltac:(lia))).
      assert (b:TwoMore.accMass f n=0) by (apply (proj2 ih);intros;apply w;lia). lia.
Qed.

Theorem carry_law : CarryLaw.
Proof.
  intros n a b. split.
  - intros [f [[s [t h]] q]].
    unfold TwoMore.Amount,eqN,successor,zero in q.
    assert (z:forall i,i<=S n -> f i=0).
    { intros. apply (proj1 (sum_empty _ _) q). lia. }
    unfold TwoMore.Ledger,allN,both,eqN,leN,ltN,implies,successor,zero,addN in h.
    destruct h as [_ [rows [first [cols last]]]].
    split;[|unfold eqN,successor,zero;rewrite last;apply z;lia].
    exists s,t. unfold PictureDay.Panel,both,allN,implies,leN,ltN,eqN,successor,addN,zero.
    split.
    + intros i hi. specialize (rows i (ltac:(lia))).
      rewrite (row_before _ _ _ hi),z in rows;lia.
    + split;[exact first|]. split.
      * intros i hi. specialize (cols i (ltac:(lia))). rewrite z in cols;lia.
      * specialize (cols n (ltac:(lia))). specialize (rows (S n) (Nat.le_refl _)).
        rewrite row_end in rows. rewrite z in cols;lia.
  - intros [[s [t h]] endBin].
    unfold PictureDay.Panel,allN,both,implies,eqN,leN,ltN,addN,successor,zero in h.
    destruct h as [rows [first [cols last]]].
    exists (fun _=>0). split.
    + exists (TwoMore.Pad (S n) s),(TwoMore.Pad (S n) t).
      unfold TwoMore.Ledger,both,allN,implies,leN,ltN,eqN,zero,successor,addN.
      split;[reflexivity|]. split.
      * intros i hi. destruct (Nat.eq_dec i (S n)) as [->|ne].
        -- rewrite !row_end. reflexivity.
        -- rewrite !row_before by lia. specialize (rows i (ltac:(lia))). lia.
      * split;[rewrite row_before;[exact first|lia]|]. split;[|exact endBin].
        intros i hi. rewrite (row_before n t i) by lia.
        destruct (Nat.eq_dec i n) as [->|ne].
        -- rewrite row_end. lia.
        -- rewrite row_before by lia. specialize (cols i (ltac:(lia))). lia.
    + apply (proj2 (sum_empty _ _)). intros;reflexivity.
Qed.
