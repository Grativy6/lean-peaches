From Stdlib Require Import ZArith Arith Lia List.
Require DepthReader SixTables OrbitCounts.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMask (f : (nat -> bool) -> Prop) := forall s, f s.
Definition plusN (a b : nat) := a+b.
Definition publicCount := OrbitCounts.seen.
Definition flag (i:nat) := orb (Nat.eqb (i mod 4) 1) (Nat.eqb (i mod 4) 2).
Definition someRead (p:(nat->bool->nat->nat)->Prop) := exists reader,p reader.

Definition Menu : nat -> Prop :=
fun k => either (eqN k 14) (either (eqN k 29) (either (eqN k 46)
  (either (eqN k 27) (either (eqN k 91) (eqN k 123)))))
.

Definition Reader : nat -> (nat -> bool) -> Prop :=
fun k f => someRead (fun g => allN (fun b => allN (fun j =>
  eqN (g (publicCount k b) (f b) j) (publicCount k (plusN b j)))))
.

Definition Works : (nat -> bool) -> Prop :=
fun f => allN (fun k => implies (Menu k) (Reader k f))
.

Definition Apart : (nat -> bool) -> nat -> nat -> Prop :=
fun f i j => negP (eqB (f i) (f j))
.

Definition Conditions : (nat -> bool) -> Prop :=
fun f => both (Apart f 6 7) (both (Apart f 8 9) (both (Apart f 10 11)
  (both (Apart f 12 13) (both (Apart f 14 15) (both (Apart f 16 17)
  (both (Apart f 18 19) (Apart f 9 11)))))))
.

Definition Repeats : (nat -> bool) -> nat -> Prop :=
fun f d => allN (fun b => eqB (f (plusN b d)) (f b))
.

Definition EightLaw : Prop :=
allMask (fun f => iffP (Works f) (Conditions f))
.

Definition WitnessLaw : Prop :=
both (Works flag) (Repeats flag 4)
.

Definition CycleLaw : Prop :=
allMask (fun f => allN (fun d => implies (Works f) (implies (ltN 0 d)
  (implies (Repeats f d) (leN 4 d)))))
.

Definition CollisionLaw : Prop :=
both (both (eqN (publicCount 46 9) 968) (eqN (publicCount 46 11) 968))
     (both (eqN (publicCount 46 10) 1096) (eqN (publicCount 46 12) 1224))
.

Lemma eight f : Conditions f <-> DepthReader.separates f.
Proof.
  unfold Conditions,both,Apart,negP,eqB,DepthReader.separates,DepthReader.pairs.
  split.
  - intros H i j P. cbn [In] in P.
    destruct P as [P|[P|[P|[P|[P|[P|[P|[P|F]]]]]]]];try contradiction;inversion P;subst;tauto.
  - intro K. repeat split;apply K;cbn [In];tauto.
Qed.
Theorem eight_law : EightLaw.
Proof.
  intro f. split.
  - intro W. apply eight. exact (DepthReader.requires_all f W).
  - intro C. exact (DepthReader.fits_all f (proj1 (eight f) C)).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  split.
  - apply (proj2 (eight_law flag)). vm_compute. repeat split;discriminate.
  - intro b. unfold eqB,flag,plusN.
    rewrite Nat.Div0.add_mod. change (4 mod 4) with 0.
    rewrite Nat.add_0_r,Nat.Div0.mod_mod. reflexivity.
Qed.

Theorem cycle_law : CycleLaw.
Proof.
  intros f d W P H. unfold ltN in P. unfold leN.
  pose proof (proj1 (eight_law f) W) as [U [V [Y [_ [_ [_ [_ Z]]]]]]].
  unfold Apart,negP,eqB in U,V,Y,Z. unfold Repeats,allN,plusN,eqB in H.
  destruct (le_dec 4 d);[easy|].
  exfalso. assert (D:d=1 \/ d=2 \/ d=3) by lia. destruct D as [->|[->| ->]].
  - apply U. symmetry. apply (H 6).
  - apply Z. symmetry. apply (H 9).
  - pose proof (H 6) as A. pose proof (H 7) as B. pose proof (H 8) as C.
    cbn in A,B,C. rewrite A in V. rewrite B,C in Y.
    destruct (f 6),(f 7),(f 8);congruence.
Qed.

Local Opaque OrbitCounts.seen.
Theorem collision_law : CollisionLaw.
Proof.
  unfold CollisionLaw,both,eqN,publicCount.
  split;split;apply Nat2Z.inj;rewrite SixTables.all46;vm_compute;reflexivity.
Qed.
