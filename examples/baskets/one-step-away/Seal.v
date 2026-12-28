From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider.
Import ListNotations.

Definition Tag := nat -> nat.
Definition allTag (f : Tag -> Prop) := forall a, f a.
Definition someTag (f : Tag -> Prop) := exists a, f a.
Definition someGate (f : (Frame -> nat -> Prop) -> Prop) := exists g, f g.
Definition middle k := if k =? 15 then 1 else 0.

Definition Reads : Tag -> Prop :=
fun tag => someGate (fun g => allFrame (fun r => allFrame (fun t =>
  implies (Thirty r t)
    (iffP (g (joinRows r t) (tag (size r))) (BothSafe r t)))))
.

Definition Separates : Tag -> Prop :=
fun tag => allN (fun k => implies (leN k (times two fifteen))
  (implies (eqN (tag k) (tag fifteen)) (eqN k fifteen)))
.

Definition FitsIn : nat -> Tag -> Prop :=
fun bits tag => allN (fun k => implies (leN k (times two fifteen))
  (ltN (tag k) (power bits)))
.

Definition SealLaw : Prop :=
allTag (fun tag => iffP (Reads tag) (Separates tag))
.

Definition HalfLaw : Prop :=
both (FitsIn one middle) (Reads middle)
.

Definition BitLaw : Prop :=
allN (fun n => iffP (someTag (fun tag => both (FitsIn n tag) (Reads tag))) (leN one n))
.

Lemma recover_middle (r t : Frame) (h : length r=15) :
    firstn 15 (r++t)=r /\ skipn 15 (r++t)=t.
Proof.
  rewrite <-h,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
  cbn [firstn skipn app]. rewrite app_nil_r. auto.
Qed.

Theorem seal_law : SealLaw.
Proof.
  intro tag. split.
  - intros [g read] k bound key.
    pose (stream:=tray++tray).
    pose (r:=firstn k stream). pose (t:=skipn k stream).
    assert (e : joinRows r t = joinRows tray tray) by exact (firstn_skipn k stream).
    assert (len : size r=k).
    { unfold size,r. rewrite length_firstn. apply Nat.min_l. exact bound. }
    assert (total : Thirty r t)by(unfold Thirty;rewrite e;reflexivity).
    change (k=15). rewrite <-len. apply (proj1 (cut_law r t e)).
    apply (proj1 (read r t total)). change (tag k=tag 15) in key.
    rewrite e,len,key. exact (proj2 (read tray tray eq_refl) two_safe).
  - intro separates.
    exists (fun rows mark => mark=tag 15 /\ BothSafe (firstn 15 rows) (skipn 15 rows)).
    intros r t len.
    assert (same : size r=15 -> (BothSafe (firstn 15 (joinRows r t)) (skipn 15 (joinRows r t)) <-> BothSafe r t)).
    { intro h. unfold joinRows. destruct (recover_middle r t h) as [x y]. now rewrite x,y. }
    split.
    + intros [key works].
      assert (bound : size r <=30).
      { change (length (r++t)=30) in len. rewrite length_app in len. unfold size. lia. }
      exact (proj1 (same (separates _ bound key)) works).
    + intro works. pose proof (proj1 (proj1 (proj1 (divider_law r t len) works)))as h.
      exact (conj (f_equal tag h) (proj2 (same h) works)).
Qed.

Theorem half_law : HalfLaw.
Proof.
  split.
  - intros k _. change ((if k=?15 then 1 else 0)<2). destruct (k=?15);lia.
  - apply (proj2 (seal_law middle)). intros k _ e.
    change ((if k=?15 then 1 else 0)=1) in e. destruct (k=?15)eqn:h.
    apply Nat.eqb_eq. exact h. discriminate.
Qed.
Theorem bit_law : BitLaw.
Proof.
  intro n. split.
  - intros [tag [fits ok]]. destruct n as [|k].
    + assert (u : tag 0 < 1) by exact (fits 0 (Nat.le_0_l _)).
      assert (v : tag 15 < 1) by exact (fits 15 ltac:(change (15<=30);lia)).
      assert (impossible : 0=15).
      { apply (proj1 (seal_law tag) ok 0 (Nat.le_0_l _)). change (tag 0=tag 15). lia. }
      discriminate.
    + change (1<=S k). lia.
  - intro e. exists middle. split.
    + intros k bound. apply (Nat.lt_le_trans _ _ _ (proj1 half_law k bound)).
      apply Nat.pow_le_mono_r. lia. exact e.
    + exact (proj2 half_law).
Qed.
