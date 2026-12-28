From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven.
Import ListNotations.

Inductive Delivery : nat -> Frame -> Frame -> Prop :=
 | done d : Delivery d [] []
 | keep d r t x : Delivery d r t -> Delivery d (x::r) (x::t)
 | skip d r t x : Delivery d r t -> Delivery (S d) (x::r) t.

Definition Survives : nat -> Frame -> Prop :=
fun d r => allFrame (fun t => implies (Delivery d r t) (Works seven t zero zero one))
.

Definition Margin : nat -> Frame -> Prop :=
fun d r => allSeen (fun s => implies (leN two (Dist seven empty s))
  (leN (successor d) (score seven one r s)))
.

Definition Fresh : Frame -> Prop :=
fun r => allSeen (fun s => leN (score seven zero r s) one)
.

Definition CopyPlan : nat -> nat -> Prop :=
fun d m => someFrame (fun r => both (leN (size r) m) (Survives d r))
.

Definition FreshPlan : nat -> nat -> Prop :=
fun d m => someFrame (fun r => both (leN (size r) m) (both (Fresh r) (Survives d r)))
.

Definition LossLaw : Prop :=
allN (fun d => allFrame (fun r => iffP (Survives d r) (Margin d r)))
.

Definition CopyLaw : Prop :=
allN (fun d => allN (fun m =>
  iffP (CopyPlan d m) (leN (times fifteen (successor d)) m)))
.

Lemma remaining d r t (h : Delivery d r t) s :
    score 7 1 r s <= score 7 1 t s + d.
Proof.
  induction h;cbn [score];try lia.
  unfold ball at 1. destruct (Dist 7 x s <=? 1);lia.
Qed.

Lemma erase_near s r d (h : score 7 1 r s <= d) :
    exists t, Delivery d r t /\ score 7 1 t s = 0.
Proof.
  revert d h. induction r as [|x r ih];intros d h.
  - exists []. split. constructor. reflexivity.
  - cbn [score] in h. unfold ball at 1 in h. destruct (Dist 7 x s <=? 1)eqn:e.
    + destruct d as [|d]. lia.
      destruct (ih d ltac:(lia)) as [t [a b]]. exists t. split. constructor. exact a. exact b.
    + destruct (ih d ltac:(lia)) as [t [a b]]. exists (x::t). split. constructor. exact a.
      cbn [score]. unfold ball at 1. now rewrite e.
Qed.

Theorem loss_law : LossLaw.
Proof.
  intros d r. split.
  - intros h s far. change (2 <= Dist 7 empty s) in far.
    change (S d <= score 7 1 r s). destruct (le_dec (score 7 1 r s) d) as [small|]. 2:lia.
    destruct (erase_near s r d small) as [t [ok e]].
    pose proof (proj1 (near_iff 7 1 t s) ((proj1 (uniform_law 7 t 0 0 1) (h t ok)) s)) as need.
    unfold load in need. cbn [score] in need. unfold ball at 1 in need.
    destruct (Dist 7 empty s <=? 1)eqn:q. apply Nat.leb_le in q. lia. lia.
  - intros h t ok. apply (proj2 (uniform_law _ _ 0 0 1)). intro s.
    apply (proj2 (near_iff 7 1 t s)). unfold load. cbn [score]. unfold ball at 1.
    destruct (Dist 7 empty s <=? 1)eqn:q. lia. apply Nat.leb_gt in q.
    assert (low : S d <= score 7 1 r s) by (apply (h s);exact q).
    pose proof (remaining d _ _ ok s). lia.
Qed.

Lemma mass_scale n c (f : Rule) :
    mass n (fun s => c * f s) = c * mass n f.
Proof.
  revert f. induction n as [|n ih];intro f. reflexivity.
  cbn [mass]. rewrite !ih,Nat.mul_add_distr_l. reflexivity.
Qed.

Lemma sum_rows n k (r t : Frame) s :
    score n k (r ++ t) s = score n k r s + score n k t s.
Proof. induction r as [|x r ih]. reflexivity. cbn [app score]. rewrite ih. lia. Qed.

Lemma copy_bound d r (h : Margin d r) : 15 * S d <= length r.
Proof.
  assert (bound : mass 7 (fun _=> S d) <=
      mass 7 (fun s => S d * ball 7 1 empty s + score 7 1 r s)).
  { apply mass_ge. intro s. unfold ball at 1. destruct (Dist 7 empty s <=? 1)eqn:q.
    - lia.
    - apply Nat.leb_gt in q. assert (low : S d <= score 7 1 r s) by (apply (h s);exact q). lia. }
  rewrite constant_mass,mass_add,mass_scale,one_mass,score_mass in bound.
  change (128*S d <= S d*8 + length r*8) in bound. lia.
Qed.

Lemma tray_far s (far : leN two (Dist seven empty s)) : score 7 1 tray s = 1.
Proof.
  pose proof (proj2 inventory_law s) as h.
  change (ball 7 1 empty s + score 7 1 tray s = 1) in h.
  change (2<=Dist 7 empty s) in far. unfold ball at 1 in h.
  destruct (Dist 7 empty s <=? 1)eqn:q. apply Nat.leb_le in q. lia. exact h.
Qed.

Fixpoint copies d : Frame :=
  match d with O => tray | S i => tray ++ copies i end.

Lemma copy_upper d : length (copies d) = 15*S d /\ Margin d (copies d).
Proof.
  induction d as [|d [a b]].
  - split. reflexivity. intros s far. exact (Nat.eq_le_incl _ _ (eq_sym (tray_far s far))).
  - split.
    + change (length (tray ++ copies d) = 15*S(S d)). rewrite length_app,a.
      change (15+15*S d=15*S(S d)). lia.
    + intros s far. change (S(S d) <= score 7 1 (tray ++ copies d) s).
      specialize (b s far). change (S d <= score 7 1 (copies d) s)in b.
      rewrite sum_rows,(tray_far s far). lia.
Qed.
Theorem copy_law : CopyLaw.
Proof.
  intros d m. split.
  - intros [r [l h]]. exact (Nat.le_trans _ _ _ (copy_bound d r (proj1 (loss_law _ _) h)) l).
  - intro h. exists (copies d). split.
    + change (length (copies d) <= m). rewrite (proj1 (copy_upper d)). exact h.
    + exact (proj2 (loss_law _ _) (proj2 (copy_upper d))).
Qed.
