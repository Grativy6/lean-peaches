From Stdlib Require Import Arith Lia Bool List PeanoNat.
Import ListNotations.

Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition deny (p : Prop) := ~ p.
Definition implies (a b : Prop) := a -> b.
Definition iffP (a b : Prop) := a <-> b.
Definition allN (p : nat -> Prop) := forall i, p i.
Definition allB (p : bool -> Prop) := forall b, p b.
Definition someN (p : nat -> Prop) := exists i, p i.
Definition someB (p : bool -> Prop) := exists b, p b.
Definition eqN (i j : nat) := i = j.
Definition leN (i j : nat) := i <= j.
Definition ltN (i j : nat) := i < j.
Definition eqB (a b : bool) := a = b.
Definition porch := false.
Definition dust := true.
Definition yes := true.
Definition choose (b : bool) (i j : nat) := if b then i else j.
Definition test (b : bool) (p q : Prop) := if b then p else q.
Definition same := Nat.eqb.
Definition plus := Nat.add.
Definition times := Nat.mul.
Definition sub := Nat.sub.
Definition qr (n d : nat) := (n/d, n mod d).
Definition refunded (n d : nat) := qr n d = (0,n).
Definition identical (n d e : nat) := qr n d = qr n e.

Definition vec (a b c d e f g h i j : nat) : nat -> nat :=
  fun k => nth k [a;b;c;d;e;f;g;h;i;j] 0.
Definition sumTen (f : nat -> nat) := fold_right Nat.add 0 (map f (seq 0 10)).

Definition RefundLaw : Prop :=
allN (fun n => allN (fun d =>
  iffP (refunded n d) (either (eqN d 0) (ltN n d))))
.

Definition SameLaw : Prop :=
allN (fun n => allN (fun d => allN (fun e =>
  iffP (identical n d e) (either (eqN d e) (both (refunded n d) (refunded n e))))))
.

Definition IsolateLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (allN (fun d => implies (refunded n d) (iffP (leN d k) (eqN d 0))))
       (leN k n)))
.

Definition TailLaw : Prop :=
allN (fun n => allN (fun limit =>
  someN (fun d => someN (fun e =>
    both (ltN d e) (both (refunded n d) (both (refunded n e)
      (allN (fun k => implies (leN k limit) (both (ltN k d) (ltN k e))))))))))
.

Definition Slot : nat -> nat -> nat -> nat -> nat -> nat :=
fun d j a i v => choose (same j i) a (times v d)
.

Definition Rows : bool -> nat -> nat -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun b ab ac ad bc bd cd p q =>
  both (eqN (plus (plus ab cd) p) (plus (plus ac ad) (plus bc bd)))
    (test b
      (eqN (plus (plus (times 7 ab) (times 15 cd)) q)
           (plus (plus (times 3 ac) (times 5 ad)) (plus (times 21 bc) (times 35 bd))))
      (eqN (plus (plus (times 2 ab) ad) (plus (times 2 bd) q))
           (plus (times 4 ac) (plus (times 8 bc) (times 4 cd)))))
.

Definition Packet : bool -> nat -> nat -> nat -> Prop :=
fun b d j a =>
  Rows b (Slot d j a 0 22) (Slot d j a 1 64) (Slot d j a 2 17) (Slot d j a 3 54)
         (Slot d j a 4 7) (Slot d j a 5 47) (Slot d j a 6 71) (Slot d j a 7 797)
.

Definition RepairLaw : Prop :=
allB (fun b => allN (fun d => allN (fun j => allN (fun a =>
  implies (ltN 0 d)
    (iffP (Packet b d j a)
      (either (both (eqB b porch) (both (eqN j 0) (eqN a (times 24 d))))
              (both (eqB b dust) (both (eqN j 6) (eqN a (times 73 d))))))))))
.

Definition Agrees : nat -> Prop :=
fun k => someB (fun r => allB (fun b => allN (fun d => allN (fun j => allN (fun a =>
  implies (ltN 0 d) (implies (Packet b d j a)
    (iffP (eqB r yes) (leN (Slot d j a 0 22) (times k d)))))))))
.

Definition CutoffLaw : Prop :=
allN (fun k => iffP (Agrees k) (either (ltN k 22) (leN 24 k)))
.

Definition DeskLaw : Prop :=
both (deny (Agrees 23)) (Agrees 24)
.

Definition Apoint : nat -> nat :=
vec 4 1 0 0 0 0 0 0 0 0
.

Definition Bpoint : bool -> nat -> nat :=
fun b => vec 0 (choose b 1 0) 2 1 1 (choose b 0 1) 0 0 0 0
.

Definition Cpoint : nat -> nat :=
vec 0 0 0 0 0 0 6 3 1 1
.

Definition Dpoint : nat -> nat :=
vec 0 0 0 0 0 0 0 0 0 0
.

Definition Squared : (nat -> nat) -> (nat -> nat) -> nat :=
fun u v => sumTen (fun i =>
  plus (times (sub (u i) (v i)) (sub (u i) (v i)))
       (times (sub (v i) (u i)) (sub (v i) (u i))))
.

Definition GeometryLaw : Prop :=
allB (fun b =>
  both (eqN (Squared Apoint (Bpoint b)) (choose b 22 24))
  (both (eqN (Squared Apoint Cpoint) 64)
  (both (eqN (Squared Apoint Dpoint) 17)
  (both (eqN (Squared (Bpoint b) Cpoint) 54)
  (both (eqN (Squared (Bpoint b) Dpoint) 7)
  (both (eqN (Squared Cpoint Dpoint) 47)
  (both (eqN (Squared (fun i => plus (Apoint i) (Bpoint b i)) Cpoint) (choose b 73 71))
        (eqN (Squared (fun i => plus (Apoint i) (times (choose b 7 2) (Bpoint b i)))
                      (fun i => times (choose b 3 4) (Cpoint i))) 797))))))))
.

Theorem refund_law : RefundLaw.
Proof.
  intros n d. unfold refunded, qr, iffP, either, eqN, ltN. split.
  - intro h. destruct d as [|d]; [now left|right].
    injection h as _ r. pose proof (Nat.mod_upper_bound n (S d) ltac:(lia)). lia.
  - intros [->|h]; [reflexivity|].
    now rewrite (Nat.div_small n d h), (Nat.mod_small n d h).
Qed.

Lemma reconstruction n d : n = d * (n/d) + n mod d.
Proof.
  destruct d; [reflexivity|apply Nat.div_mod; lia].
Qed.

Theorem same_law : SameLaw.
Proof.
  intros n d e. unfold iffP, identical, refunded, qr, either, eqN, both. split.
  - intro h. injection h as q r.
    pose proof (reconstruction n d) as a. pose proof (reconstruction n e) as b.
    destruct (Nat.eq_dec (n/d) 0) as [z|nz].
    + right. rewrite <- q, <- r, z. rewrite z, Nat.mul_0_r, Nat.add_0_l in a.
      now rewrite <- a.
    + left. rewrite <- q, <- r in b.
      apply (proj1 (Nat.mul_cancel_r d e (n/d) nz)). lia.
  - intros [->|[a b]]; congruence.
Qed.

Theorem isolate_law : IsolateLaw.
Proof.
  intros n k. split.
  - intro h. unfold leN. destruct (Nat.le_gt_cases k n); [assumption|].
    pose proof (proj1 (h k (proj2 (refund_law _ _) (or_intror H))) (Nat.le_refl _)) as e.
    unfold eqN in e. lia.
  - intros limit d s. apply (proj1 (refund_law _ _)) in s.
    unfold either, iffP, eqN, ltN, leN in *. lia.
Qed.

Theorem tail_law : TailLaw.
Proof.
  intros n limit. exists (n+limit+1), (n+limit+2).
  unfold both, ltN, allN, implies, leN.
  repeat split; try (apply (proj2 (refund_law _ _)); right; unfold ltN); intros; lia.
Qed.

Theorem repair_law : RepairLaw.
Proof.
  intros b d j amount pos.
  unfold iffP, Packet, Rows, both, either, Slot, eqN, eqB, porch, dust, same, plus, times.
  unfold ltN in pos.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]], b;
    cbn [Nat.eqb choose test]; intuition lia.
Qed.

Lemma reading b d j a :
   0 < d -> Packet b d j a -> Slot d j a 0 22 = choose b 22 24 * d.
Proof.
  intros pos packet. destruct (proj1 (repair_law _ _ _ _ pos) packet)
    as [[hb [hj ha]]|[hb [hj ha]]]; unfold eqN in hj,ha; unfold eqB in hb;
    subst b j a; reflexivity.
Qed.

Theorem cutoff_law : CutoffLaw.
Proof.
  intros k. split.
  - intros [r h].
    assert (p : Packet porch 1 0 24).
    { apply (proj2 (repair_law _ _ _ _ (Nat.lt_0_succ _))). now left; repeat split. }
    assert (q : Packet dust 1 6 73).
    { apply (proj2 (repair_law _ _ _ _ (Nat.lt_0_succ _))). now right; repeat split. }
    pose proof (h _ 1 _ _ (Nat.lt_0_succ _) p) as a.
    pose proof (h _ 1 _ _ (Nat.lt_0_succ _) q) as b.
    change (r = true <-> 24 <= k * 1) in a.
    change (r = true <-> 22 <= k * 1) in b.
    unfold either, ltN, leN. destruct (Nat.lt_ge_cases k 22) as [small|large].
    + now left.
    + right. rewrite Nat.mul_1_r in a,b. exact (proj1 a (proj2 b large)).
  - intro limit. exists (24 <=? k).
    intros b d j a pos h. unfold either,ltN,leN in limit.
    unfold iffP, eqB, yes, leN, times. rewrite (reading _ _ _ _ pos h).
    rewrite Nat.leb_le, <- (Nat.mul_le_mono_pos_r _ _ _ pos).
    destruct b; cbn [choose]; lia.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - intro h. apply (proj1 (cutoff_law _)) in h. unfold either, ltN, leN in h. lia.
  - apply (proj2 (cutoff_law _)). right. apply Nat.le_refl.
Qed.

Theorem geometry_law : GeometryLaw.
Proof.
  intros [|]; vm_compute; repeat split; reflexivity.
Qed.
