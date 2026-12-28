(* Reduce arbitrary coefficient lists by the monic count, keeping k
   integer slots even for the zero remainder. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import NaturalOrder RowPolys PolynomialRows SplitRows HighFactors SlotHeight TapeShift.
Open Scope Z_scope.
Import ListNotations.

Definition rule k h := length h=k /\ forall x,x^Z.of_nat k=poly k x+val x h.

Lemma top_rule k f : shape k 1 f ->
  exists h,length h=k /\ forall x,x^Z.of_nat k=f x+val x h.
Proof.
  revert f. induction k;intros f F.
  - exists [];split;[reflexivity|]. intro x. rewrite Nat2Z.inj_0,Z.pow_0_r,(F x). cbn [val];ring.
  - destruct F as [g [G E]]. destruct (IHk _ G) as [h [L H]].
    exists (-f 0::h). split;[cbn [length];lia|].
    intro x;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
    rewrite H,(E x). cbn [val];ring.
Qed.
Lemma has_rule k : exists h,rule k h.
Proof. exact (top_rule _ _ (from_grade _ _ _ _ _ (monic k))). Qed.

Fixpoint compact (k:nat) (h p:tape) : tape :=
  match p with
  | []=>repeat 0 k
  | z::q=>
    let a:=z::compact k h q in
    add (firstn k a) (scale (atIndex k a) h)
  end.
Lemma length_compact k h p : rule k h -> length (compact k h p)=k.
Proof.
  intros [L _]. induction p;cbn [compact].
  - apply repeat_length.
  - rewrite len_add,length_firstn. unfold scale. rewrite length_map,L. lia.
Qed.
Lemma zeros k x : val x (repeat 0 k)=0.
Proof. induction k;[reflexivity|]. cbn [repeat val]. rewrite IHk;ring. Qed.

Lemma compact_at k h p x : rule k h ->
  (poly k x | val x p-val x (compact k h p)).
Proof.
  intro R. induction p as [|z p I].
  - cbn [compact val]. rewrite zeros. apply Z.divide_0_r.
  - cbn [compact]. set (a:=z::compact k h p).
    pose proof (split_at x k a ltac:(unfold a;cbn [length];rewrite length_compact by assumption;lia)) as T.
    fold (atIndex k a) in T. rewrite (proj2 R x) in T.
    destruct I as [v V]. exists (x*v+atIndex k a).
    rewrite add_at,scale_at.
    replace (val x (firstn k a)) with (val x a-(poly k x+val x h)*atIndex k a) by lia.
    replace (val x a) with (z+x*val x (compact k h p)) by reflexivity.
    replace (val x (z::p)) with (z+x*val x p) by reflexivity.
    replace (val x p) with (v*poly k x+val x (compact k h p)) by lia. ring.
Qed.

Lemma zero_mass k : mass (repeat 0 k)=0.
Proof. induction k;[reflexivity|]. cbn [mass repeat]. rewrite IHk;reflexivity. Qed.
Lemma smaller p k : mass (firstn k p)<=mass p.
Proof.
  revert k. induction p;intros [|k];cbn [firstn mass];try apply positive_mass;try lia.
  - pose proof (positive_mass p);lia.
  - specialize (IHp k);lia.
Qed.
Lemma cap_at p k : Z.abs (atIndex k p)<=mass p.
Proof.
  destruct (lt_dec k (length p)).
  - apply mass_binds,nth_In;assumption.
  - unfold atIndex. rewrite nth_overflow by lia. apply positive_mass.
Qed.

Lemma compact_price k h p w : 1+mass h<=bits w ->
   mass (compact k h p)<=bits (w*length p)*mass p.
Proof.
  intro W. induction p as [|z p I].
  - cbn [compact mass]. rewrite zero_mass;lia.
  - cbn [compact]. set (a:=z::compact k h p).
    eapply Z.le_trans;[apply mass_add|]. rewrite mass_scale.
    assert (L:mass (firstn k a)+Z.abs (atIndex k a)*mass h <= (1+mass h)*mass a).
    { rewrite Z.mul_add_distr_r,Z.mul_1_l,Z.mul_comm.
      pose proof (smaller a k). pose proof (cap_at a k). pose proof (positive_mass h);nia. }
    eapply Z.le_trans;[exact L|].
    cbn [length]. rewrite Nat.mul_succ_r,concat.
    replace (bits (w*length p)*bits w*mass (z::p))
      with (bits w*(bits (w*length p)*mass (z::p))) by ring.
    apply Z.mul_le_mono_nonneg;[pose proof (positive_mass h);lia|exact W|apply positive_mass|].
    unfold a;cbn [mass]. rewrite Z.mul_add_distr_l.
    pose proof (positive (w*length p)). nia.
Qed.
Definition bytes w d L := (L+(w+1)*(d+2))%nat.
Definition row k h p q i := compact k h (line p q i).

Lemma row_cost k h p q d L w i :
    (length p<=S d)%nat -> (length q<=S d)%nat ->
    limited (bits L) p -> limited (bits L) q -> 1+mass h<=bits w ->
    limited (bits (bytes w d L)) (row k h p q i).
Proof.
  intros D E A B W. destruct (line_cost _ _ _ _ i D E A B) as [U V].
  intros c C. pose proof (mass_binds _ c C) as T.
  apply (Z.le_trans _ _ _ T). unfold row. eapply Z.le_trans;[apply (compact_price _ _ _ _ W)|].
  unfold bytes. replace (L+(w+1)*(d+2))%nat with (w*(d+2)+(L+(d+2)))%nat by ring.
  rewrite concat. apply Z.mul_le_mono_nonneg;
    [pose proof (positive (w*length (line p q i)));lia|
     apply bits_mono,Nat.mul_le_mono_l;exact U|apply positive_mass|exact V].
Qed.
Lemma row_agreement k h p q a b i x : rule k h ->
    row k h p q i=row k h a b i ->
    (poly k x|pairKey p q x i x - pairKey a b x i x).
Proof.
  intros R E. unfold row in E.
  pose proof (compact_at _ _ (line p q i) x R) as U.
  pose proof (compact_at _ _ (line a b i) x R) as V.
  rewrite E,line_at in U. rewrite line_at in V.
  replace (pairKey p q x i x - pairKey a b x i x)
     with (pairKey p q x i x-val x (compact k h (line a b i))-
           (pairKey a b x i x-val x (compact k h (line a b i)))) by ring.
  now apply Z.divide_sub_r.
Qed.
