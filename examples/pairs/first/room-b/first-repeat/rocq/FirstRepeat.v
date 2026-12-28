From Stdlib Require Import Arith Lia.
Require EndColors.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMask (f : (nat -> bool) -> Prop) := forall s, f s.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition bits := EndColors.bits.
Definition pattern := EndColors.pattern.
Definition parity (n:nat) := n mod 2.
Definition alternate := EndColors.alternate.
Definition allObs (p:(nat->nat->Prop)->Prop) := forall obs,p obs.
Definition source := EndColors.given.

Definition EndAt : (nat -> bool) -> (nat -> bool) -> nat -> nat -> Prop :=
fun x w i d => both (allN (fun j => implies (ltN j d) (eqB (x (plusN i j)) (w j))))
  (negP (eqB (x (plusN i d)) (w d)))
.

Definition Forces : (nat -> bool) -> nat -> Prop :=
fun w n => allMask (fun x => allN (fun r => implies (ltN r 2)
  (someN (fun i => someN (fun d => both (ltN (plusN i d) n)
    (both (EndAt x w i d) (eqN (parity (plusN (plusN i d) 1)) r)))))))
.

Definition Turn : (nat -> bool) -> nat -> Prop :=
fun w d => both (ltN 0 d) (both (eqN (parity d) 0)
  (both (allN (fun j => implies (ltN j d) (eqB (w j) (alternate (w 0) j))))
     (negP (eqB (w d) (alternate (w 0) d)))))
.

Definition Reports : (nat -> nat -> Prop) -> nat -> nat -> nat -> Prop :=
fun obs n z l => allN (fun i => allN (fun d => implies (ltN i 6) (implies (ltN (plusN i d) l)
  (implies (EndAt (bits z) pattern i d)
    (allN (fun r => iffP (obs (plusN n i) r)
      (eqN (parity (plusN (plusN (plusN n i) d) 1)) r)))))))
.

Definition Model : (nat -> nat -> Prop) -> Prop :=
fun obs => both (allN (fun n => implies (leN 41 n)
  (someN (fun z => both (ltN z 64) (Reports obs n z 6))))) (Reports obs 210 229 8)
.

Definition Sharp : (nat -> nat -> Prop) -> Prop :=
fun obs => both (allN (fun n => implies (leN 41 n) (allN (fun r => implies (ltN r 2)
    (someN (fun i => both (ltN i 6) (obs (plusN n i) r)))))))
  (allN (fun i => implies (ltN i 5)
    (both (obs (plusN 210 i) 1) (negP (obs (plusN 210 i) 0)))))
.

Definition TurningLaw : Prop :=
allMask (fun w => allN (fun n => iffP (Forces w n)
   (someN (fun d => both (leN (plusN d 2) n) (Turn w d)))))
.

Definition LengthLaw : Prop :=
allN (fun n => iffP (Forces pattern n) (leN 6 n))
.

Definition ModelLaw : Prop :=
allObs (fun obs => implies (source obs) (Model obs))
.

Definition WindowLaw : Prop :=
allObs (fun obs => implies (Model obs) (Sharp obs))
.

Definition OriginalLaw : Prop :=
allObs (fun obs => implies (source obs) (Sharp obs))
.

Theorem turning_law : TurningLaw.
Proof.
  intros w n. split;[apply EndColors.necessary|].
  intros [d [L T]]. exact (EndColors.sufficient w n d L T).
Qed.
Theorem length_law : LengthLaw.
Proof. exact EndColors.six. Qed.
Theorem model_law : ModelLaw.
Proof. exact EndColors.read. Qed.
Theorem window_law : WindowLaw.
Proof. exact EndColors.answer. Qed.
Theorem original_law : OriginalLaw.
Proof. intros obs H. exact (window_law obs (model_law obs H)). Qed.
