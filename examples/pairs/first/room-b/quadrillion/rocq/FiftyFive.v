From Stdlib Require Import List ZArith Arith Lia.
Require FourSites WordLifts PolynomialRows WholeCount CoverData BranchModel TopPairs.
Import ListNotations.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition asN := Z.to_nat.
Definition powTwo (k:nat) := 2^k.
Definition low k d := k mod 2^d.
Definition someList (P:list nat->Prop) := exists xs,P xs.
Definition inList := @In nat.
Definition uniqueRows := @NoDup nat.
Definition lengthN := @length nat.
Definition reaches := FourSites.reaches.

Definition Allowance : nat :=
asN 1082027908414798
.

Definition Count : nat :=
asN 1082027908414794
.

Definition Roster : nat -> nat -> nat -> Prop :=
fun k q n => someList (fun xs => both (uniqueRows xs) (both
  (allN (fun r => iffP (reaches k q r) (inList r xs))) (eqN (lengthN xs) n)))
.

Definition Reads : nat -> nat -> Prop :=
fun k q => allN (fun m => allN (fun x => allN (fun y =>
  implies (reaches k m x) (implies (reaches k m y)
    (implies (eqN (low x q) (low y q)) (eqN x y))))))
.

Definition Twins : nat -> nat -> Prop :=
fun k x => both (reaches k 55 x) (reaches k 55 (plusN x (powTwo 54)))
.

Definition Six : nat -> Prop :=
fun x => either (eqN x (asN 1038076369135624))
  (either (eqN x (asN 911008822460434))
  (either (eqN x (asN 1067625790570534))
  (either (eqN x (asN 103583370444822))
  (either (eqN x (asN 1002456669085707))
  (eqN x (asN 1043008923369487))))))
.

Definition ExactLaw : Prop :=
someN (fun b => allN (fun q => implies (leN b q) (Roster Allowance q Count)))
.

Definition DepthLaw : Prop :=
allN (fun q => implies (leN 55 q) (Roster Allowance q Count))
.

Definition PairLaw : Prop :=
allN (fun x => iffP (Twins Allowance x) (Six x))
.

Definition ThresholdLaw : Prop :=
allN (fun q => iffP (Reads Allowance q) (leN 55 q))
.

Lemma amount : Z.of_nat Allowance = 1082027908414798%Z.
Proof. unfold Allowance,asN;apply Z2Nat.id;discriminate. Qed.
Lemma ncount : Z.of_nat Count = 1082027908414794%Z.
Proof. unfold Count,asN;apply Z2Nat.id;discriminate. Qed.
Lemma table : BranchModel.checkTree (Z.of_nat Allowance) 0 0 CoverData.witness=true.
Proof. rewrite amount;exact CoverData.accepted. Qed.

Theorem depth_law : DepthLaw.
Proof.
  intros q H.
  pose proof (WholeCount.full_count Allowance q _ table H) as G.
  rewrite amount,CoverData.price in G.
  destruct G as [xs [A [B C]]]. exists xs;split;[exact A|].
  split;[exact B|]. apply Nat2Z.inj. rewrite ncount. exact C.
Qed.

Theorem exact_law : ExactLaw.
Proof. exists 55;exact depth_law. Qed.

Definition pairs : list Z := [1038076369135624%Z;911008822460434%Z;1067625790570534%Z;103583370444822%Z;1002456669085707%Z;1043008923369487%Z].
Lemma natural_pair (z:Z) x : (0<=z)%Z -> (z=Z.of_nat x <-> x=asN z).
Proof.
  intro B. unfold asN. rewrite <- Nat2Z.inj_iff,Z2Nat.id by assumption.
  split;apply eq_sym.
Qed.
(* Compare the binary literals before conversion. This also keeps a rejected
   proposal from trying to normalize a quadrillion unary constructors. *)
Lemma pair_spec x : In (Z.of_nat x) pairs <-> Six x.
Proof.
  unfold pairs,Six,eqN,either. cbn [In].
  repeat rewrite <- natural_pair by discriminate. assert (T: forall P:Prop,P \/ False <-> P) by tauto. rewrite T;reflexivity.
Qed.

Theorem pair_law : PairLaw.
Proof.
  intro x. unfold iffP,Twins,both,plusN,powTwo,reaches.
  rewrite <-pair_spec,<-!WholeCount.nat_seen,Nat2Z.inj_add,Nat2Z.inj_pow.
  apply (TopPairs.twin_iff _ _ _ _ table).
  - vm_compute;reflexivity.
  - rewrite amount;vm_compute;reflexivity.
  - rewrite amount;vm_compute;reflexivity.
Qed.

Lemma binary z q : Z.of_nat (low z q) = (Z.of_nat z mod PolynomialRows.bits q)%Z.
Proof. unfold low;rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;reflexivity. Qed.
Lemma small q x : q<=54 -> low x q=low (plusN x (powTwo 54)) q.
Proof.
  intro L;apply Nat2Z.inj;rewrite !binary.
  unfold plusN,powTwo;rewrite Nat2Z.inj_add,Nat2Z.inj_pow.
  apply WordLifts.mod_equal. rewrite Z.sub_add_distr,Z.sub_diag,Z.sub_0_l.
  apply Z.divide_opp_r. exact (SplitRows.raise_bits _ _ L).
Qed.

Lemma ne_step (d x:nat) : d<>0 -> x<>x+d.
Proof. lia. Qed.
Lemma split_at k x t :
   BranchModel.checkTree (Z.of_nat k) 0 0 t=true ->
   Twins k x -> forall q,Reads k q <-> 55<=q.
Proof.
  intros G [M N] q;split.
  - intro R. destruct (Nat.le_gt_cases 55 q);[exact H|].
    assert (T:q<=54) by lia.
    specialize (R _ _ _ M N (small _ _ T)).
    assert (P:powTwo 54<>0) by (unfold powTwo;apply Nat.pow_nonzero;lia).
    exfalso. exact (ne_step _ x P R).
  - intros B m r s X Y V.
    apply Nat2Z.inj. apply (WholeCount.split_all _ _ m _ _ G).
    + now apply WholeCount.nat_seen.
    + now apply WholeCount.nat_seen.
    + apply (f_equal Z.of_nat) in V;rewrite !binary in V.
      rewrite <- (WordLifts.view_more q 55 (Z.of_nat r) B),V,WordLifts.view_more by exact B.
      reflexivity.
Qed.
Theorem threshold_law : ThresholdLaw.
Proof.
  pose proof (proj2 (pair_law (asN 1038076369135624)) (or_introl eq_refl)) as T.
  exact (split_at _ _ _ table T).
Qed.
