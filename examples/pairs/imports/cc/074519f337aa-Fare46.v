(* One comparison at 46. C is measured in hundredths. *)
From Stdlib Require Import ZArith Arith Lia.
Require Hundredths.
Open Scope Z_scope.

Definition fee c u := (c*u+99)/100.
Definition amount u v t := (184*u+8832)*t+v+54.
Definition feasible c u v t :=
  2<=t /\ amount u v t<=fee c v /\ amount u v t<=Z.max 0 (fee c u-3)*(5*t).
Definition universal c :=
  forall u v, 16982<=u -> Z.max 0 (fee c u-3)<=v -> exists t,feasible c u v t.

Lemma expand u v t :
  Hundredths.bill u v (184*t) (8280*t+52) = amount u v t.
Proof. unfold Hundredths.bill,amount;ring. Qed.

Lemma round c u : c*u<=100*fee c u<=c*u+99.
Proof.
  unfold fee. pose proof (Z.div_mod (c*u+99) 100 ltac:(lia)).
  pose proof (Z.mod_pos_bound (c*u+99) 100 ltac:(lia)). lia.
Qed.

Lemma raise c b u (le:c<=b) (p:0<=u) : fee c u<=fee b u.
Proof. unfold fee;apply Z.div_le_mono;nia. Qed.

Lemma cover c u v (high:3805<=c) (base:16982<=u)
    (jump:Z.max 0 (fee c u-3)<=v) : feasible c u v (v/(5*u)).
Proof.
  pose proof (round c u) as pay.
  assert (au:3805*u<=100*fee c u) by nia.
  rewrite Z.max_r in jump by lia.
  assert (tall:35*u<=v) by lia.
  pose proof (round c v).
  assert (av:3805*v<=100*fee c v) by nia.
  set (t:=v/(5*u)).
  assert (t7:7<=t) by (unfold t;apply Z.div_le_lower_bound;lia).
  pose proof (Z.mul_div_le v (5*u) ltac:(lia)) as e.
  pose proof (Z.div_mod v (5*u) ltac:(lia)) as d.
  pose proof (Z.mod_pos_bound v (5*u) ltac:(lia)) as f.
  fold t in e,d.
  assert (lo:5*(u*t)<=v) by nia.
  assert (hi:7*v<=40*(u*t)) by nia.
  assert (ut:16982*t<=u*t) by nia.
  unfold feasible,amount;rewrite Z.max_r by lia.
  split;[lia|]. split;[nia|].
  pose proof (Z.mul_le_mono_nonneg_r _ _ t ltac:(lia) au). nia.
Qed.

Definition pinch c :=
  Z.max 0 (fee c 16982-3)<=676000 /\ forall t,~feasible c 16982 676000 t.
Lemma lower c (low:c<=3804) : pinch c.
Proof.
  pose proof (raise _ _ 16982 low ltac:(lia)) as a.
  pose proof (raise _ _ 676000 low ltac:(lia)) as b.
  change (fee 3804 16982) with 645996 in a.
  change (fee 3804 676000) with 25715040 in b.
  split;[lia|]. intros t [p [q r]]. unfold amount in *.
  assert (e:Z.max 0 (fee c 16982-3)<=645993) by lia.
  pose proof (Z.mul_le_mono_nonneg_r _ _ (5*t) ltac:(lia) e).
  nia.
Qed.

Theorem price c : universal c <-> 3805<=c.
Proof.
  split.
  - intro good. destruct (Z_le_gt_dec 3805 c);[assumption|].
    destruct (lower c ltac:(lia)) as [near no].
    destruct (good _ _ ltac:(apply Z.le_refl) near) as [t h]. exact (False_ind _ (no t h)).
  - intros high u v lo near. exists (v/(5*u)). now apply cover.
Qed.
