From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import PolynomialRows SignedFits WhichSide FirstPass KeepFactorial BeyondIt.
Require RowScale ShortPrice.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition Index := Z.
Definition allI (f:Index->Prop) := forall i:Index,(0<=i)%Z -> f i.
Definition leI (i j:Index) := (i<=j)%Z.
Definition eqI (i j:Index) := i=j.
Definition costs k n := ShortPrice.fac k*RowScale.ways n k <= (n+1)^k.
Definition price := BeyondIt.warning.
Definition early n (u:Index) := (Z.log2 (Z.of_nat n)<u)%Z.
Definition single n k := n=2*k+1.
Definition inputsA := BeyondIt.input18.
Definition inputsB := BeyondIt.input20.
Definition onlyRun := BeyondIt.unique32.
Definition fitsA c := forall n:nat,exists z:Z,(eval (Z.of_nat n) fit18=bits c*(2*z+1))%Z.
Definition fitsB c := forall n:nat,exists z:Z,(eval (Z.of_nat n) fit20=bits c*(2*z+1))%Z.
Definition budget := BeyondIt.safe.
Definition clears := WhichSide.everywhere.
Definition looks := WhichSide.test.
Definition bills (m:nat) j c s := (2^(64+c)|word (2*m) j (s+64)+1)%Z.
Definition defined m c s d := (c<=s /\ d<=64 /\ s+d<=digits m)%Z.
Open Scope Z_scope.

Definition CountLaw : Prop :=
allN (fun k => allN (fun n => implies (leN k n) (costs k n)))
.

Definition OriginalLaw : Prop :=
implies inputsA (implies inputsB (allN (fun n => allN (fun k =>
  implies (either (eqN k 18) (eqN k 20)) (implies (early n 33554432)
    (iffP (price n k) (single n k)))))))
.

Definition FactorLaw : Prop :=
both (fitsA 11) (fitsB 27)
.

Definition BeforeLaw : Prop :=
implies inputsB (both (looks 10 0 0 187695771 32)
  (negP (looks 10 0 27 187695771 0)))
.

Definition MovedLaw : Prop :=
implies inputsB (both (looks 10 0 27 187695798 5)
  (negP (looks 10 0 27 187695798 6)))
.

Definition OnlyLaw : Prop :=
implies inputsB (implies onlyRun (allI (fun s =>
  iffP (looks 10 0 27 s 5) (eqI s 187695798))))
.

Definition ForceLaw : Prop :=
allN (fun m => allI (fun j => allI (fun c => allI (fun s => allI (fun d =>
  implies (defined m c s d) (implies (bills m j c s) (looks m j c s d)))))))
.

Definition EvenALaw : Prop :=
implies inputsA (allI (fun d => iffP (clears 9 0 11 d) (leI 20 d)))
.

Definition OddALaw : Prop :=
implies inputsA (allI (fun d => iffP (clears 9 1 11 d) (leI 16 d)))
.

Definition EvenBLaw : Prop :=
implies inputsB (allI (fun d => iffP (clears 10 0 27 d) (leI 6 d)))
.

Definition OddBLaw : Prop :=
implies inputsB (allI (fun d => iffP (clears 10 1 27 d) (leI 1 d)))
.

Definition BudgetALaw : Prop :=
allI (fun u => iffP (budget 9 11 0 52 u) (leI u 33554443))
.

Definition BudgetBLaw : Prop :=
allI (fun u => iffP (budget 10 27 1 61 u) (leI u 33554444))
.

Definition ExtraALaw : Prop :=
implies inputsA (allN (fun n => implies (early n 33554443)
  (iffP (price n 18) (eqN n 37))))
.

Definition ExtraBLaw : Prop :=
implies inputsB (allN (fun n => implies (early n 33554444)
  (iffP (price n 20) (eqN n 41))))
.

Theorem count_law : CountLaw.
Proof. exact KeepFactorial.count. Qed.

Theorem original_law : OriginalLaw.
Proof. exact BeyondIt.original. Qed.

Theorem factor_law : FactorLaw.
Proof.
  destruct save18 as [_ [_ [_ [_ [_ first]]]]].
  destruct save20 as [_ [_ [_ [_ [_ second]]]]].
  split;intro n;[exact (first (Z.of_nat n))|exact (second (Z.of_nat n))].
Qed.

Theorem before_law : BeforeLaw.
Proof.
  intro info. split;[|exact (before info)].
  refine (eq_rect 187695771 (fun s=>looks 10 0 0 s 32) (old_place info) _ _);reflexivity.
Qed.

Theorem moved_law : MovedLaw.
Proof.
  intro info. split;[exact (moved_place info)|].
  refine (eq_rect 6 (fun d=>negP (looks 10 0 27 187695798 d)) (after info) _ _);reflexivity.
Qed.

Theorem only_law : OnlyLaw.
Proof. intros info one s _. exact (at_five info one s). Qed.

Theorem force_law : ForceLaw.
Proof. intros m j pj c pc s _ d pd [l [lim fit]] h. exact (forced m j c s d (conj pj pc)
 l (conj pd lim) fit h). Qed.

Theorem even_alaw : EvenALaw.
Proof. exact BeyondIt.min18_0. Qed.

Theorem odd_alaw : OddALaw.
Proof. exact BeyondIt.min18_1. Qed.

Theorem even_blaw : EvenBLaw.
Proof. exact BeyondIt.min20_0. Qed.

Theorem odd_blaw : OddBLaw.
Proof. exact BeyondIt.min20_1. Qed.

Theorem budget_alaw : BudgetALaw.
Proof. intros u _. refine (eq_rect 33554443 (fun n=>iffP (budget 9 11 0 52 u) (leI u n)) (BeyondIt.cost18 u) _ _);reflexivity. Qed.

Theorem budget_blaw : BudgetBLaw.
Proof. intros u _. refine (eq_rect 33554444 (fun n=>iffP (budget 10 27 1 61 u) (leI u n)) (BeyondIt.cost20 u) _ _);reflexivity. Qed.

Theorem extra_alaw : ExtraALaw.
Proof. exact BeyondIt.later_hit18. Qed.

Theorem extra_blaw : ExtraBLaw.
Proof. exact BeyondIt.later_hit20. Qed.
