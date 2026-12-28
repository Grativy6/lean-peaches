From Stdlib Require Import Arith Bool Lia Classical_Prop.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allP (f : Prop -> Prop) := forall p, f p.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allSet (f : (nat -> Prop) -> Prop) := forall s, f s.
Definition allMask (f : (nat -> bool) -> Prop) := forall s, f s.
Definition beforeN (a : nat) := Nat.pred a.
Definition zero := 0.
Definition yesB := true.
Definition chooseA (p d : nat) := Nat.ltb d p.

Definition Match : nat -> nat -> nat -> (nat -> Prop) -> Prop :=
fun n p q s =>
  allN (fun d => implies (ltN d n) (implies (s d) (eqB (chooseA p d) (chooseA q d))))
.

Definition Checks : nat -> nat -> (nat -> Prop) -> Prop :=
fun n p s =>
  allN (fun q => implies (leN q n) (implies (Match n p q s) (eqN q p)))
.

Definition Edges : nat -> nat -> (nat -> Prop) -> Prop :=
fun n p s =>
  both (implies (ltN zero p) (s (beforeN p))) (implies (ltN p n) (s p))
.

Definition Stable : (nat -> Prop) -> Prop :=
fun s => allN (fun d => implies (negP (negP (s d))) (s d))
.

Definition StrictLaw : Prop :=
allN (fun p => allN (fun d => iffP (eqB (chooseA p d) yesB) (ltN d p)))
.

Definition WeakLaw : Prop :=
allN (fun n => allN (fun p => allSet (fun s =>
  implies (leN p n) (iffP (Checks n p s) (Edges n p (fun d => negP (negP (s d))))))))
.

Definition StableLaw : Prop :=
allN (fun n => allN (fun p => allSet (fun s =>
  implies (Stable s) (implies (leN p n) (iffP (Checks n p s) (Edges n p s))))))
.

Definition MaskLaw : Prop :=
allN (fun n => allN (fun p => allMask (fun s =>
  implies (leN p n) (iffP (Checks n p (fun i => eqB (s i) yesB))
                          (Edges n p (fun i => eqB (s i) yesB))))))
.

Definition BoundaryLaw : Prop :=
allN (fun n => allN (fun p => allSet (fun s =>
  implies (leN p n) (iffP (Checks n p s) (Edges n p s)))))
.

Definition DneLaw : Prop :=
iffP BoundaryLaw (allP (fun a => implies (negP (negP a)) a))
.

Definition UniversalLaw : Prop :=
allN (fun n => allSet (fun s =>
  iffP (allN (fun p => implies (leN p n) (Checks n p s)))
       (allN (fun d => implies (ltN d n) (s d)))))
.

Definition SixtyLaw : Prop :=
allSet (fun s => iffP (Checks 100 60 s) (both (s 59) (s 60)))
.

Theorem strict_law : StrictLaw.
Proof. intros p d. exact (Nat.ltb_lt d p). Qed.

Theorem weak_law : WeakLaw.
Proof.
  unfold WeakLaw, Checks, Match, Edges, allN, allSet, implies, iffP, both,
    leN, ltN, negP, zero, beforeN, eqN, eqB, chooseA.
  intros n p s valid. split.
  - intro tests. split.
    + intros positive absent.
      assert (E : Nat.pred p = p).
      { apply tests; [lia|]. intros d range seen.
        assert (H : d <> Nat.pred p) by (intro eq; apply absent; now rewrite <- eq).
        destruct (Nat.ltb_spec d p), (Nat.ltb_spec d (Nat.pred p)); try reflexivity; lia. }
      lia.
    + intros room absent.
      assert (E : S p = p).
      { apply tests; [lia|]. intros d range seen.
        assert (H : d <> p) by (intro eq; apply absent; now rewrite <- eq).
        destruct (Nat.ltb_spec d p), (Nat.ltb_spec d (S p)); try reflexivity; lia. }
      lia.
  - intros [left right] q range seen.
    destruct (Nat.lt_trichotomy q p) as [smaller|[same|larger]]; [|exact same|].
    + exfalso. apply (left ltac:(lia)). intro hit.
      specialize (seen (Nat.pred p) ltac:(lia) hit).
      destruct (Nat.ltb_spec (Nat.pred p) p), (Nat.ltb_spec (Nat.pred p) q); try discriminate; lia.
    + exfalso. apply (right ltac:(lia)). intro hit.
      specialize (seen p ltac:(lia) hit).
      destruct (Nat.ltb_spec p p), (Nat.ltb_spec p q); try discriminate; lia.
Qed.

Theorem stable_law : StableLaw.
Proof.
  intros n p s stable valid. rewrite (weak_law n p s valid).
  split; intros [a b]; split.
  - intro h. apply stable. exact (a h).
  - intro h. apply stable. exact (b h).
  - intros h bad. exact (bad (a h)).
  - intros h bad. exact (bad (b h)).
Qed.

Theorem mask_law : MaskLaw.
Proof.
  intros n p s. apply (stable_law n p (fun i => eqB (s i) yesB)).
  intros d h. unfold eqB, yesB in *. destruct (s d).
  - reflexivity.
  - exfalso. apply h. discriminate.
Qed.

Theorem dne_law : DneLaw.
Proof.
  split.
  - intros rule a nn.
    assert (T : Checks 1 0 (fun _ => a)).
    { apply (proj2 (weak_law 1 0 (fun _ => a) (Nat.le_0_l 1))).
      split; [intro h; inversion h | intro h; exact nn]. }
    exact (proj2 (proj1 (rule 1 0 (fun _ => a) (Nat.le_0_l 1)) T) (Nat.lt_0_succ 0)).
  - intros eliminate n p s. apply stable_law.
    intros d h. exact (eliminate (s d) h).
Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  apply (proj2 dne_law). intros a h.
  destruct (classic a) as [v|bad]; [exact v|exfalso;exact (h bad)].
Qed.

Theorem universal_law : UniversalLaw.
Proof.
  intros n s. split.
  - intros all d h.
    exact (proj2 (proj1 (boundary_law n d s (Nat.lt_le_incl _ _ h))
      (all d (Nat.lt_le_incl _ _ h))) h).
  - intros all p valid. apply (proj2 (boundary_law n p s valid)).
    unfold Edges, both, implies, beforeN, ltN, zero. unfold leN in valid.
    split; intro h; apply all; unfold ltN; lia.
Qed.

Theorem sixty_law : SixtyLaw.
Proof.
  intro s. pose proof (boundary_law 100 60 s ltac:(unfold leN; lia)) as H.
  unfold iffP in H. unfold iffP. rewrite H.
  split.
  - intros [a b]. split.
    + exact (a ltac:(unfold ltN, zero; lia)).
    + exact (b ltac:(unfold ltN; lia)).
  - intros [a b]. split; intro h; [exact a|exact b].
Qed.
