Require Import RunNames Printer Overlap ThirdChoice Board Grouping Six Example.

Definition CountLaw : Prop :=
allPlan (fun t => allN (fun m => iffP
  (someSheet (fun f => someSheet (fun g => Guaranteed three t m f g))) (Plenty t m)))
.

Definition PublicLaw : Prop :=
allN (fun b => allN (fun k => iffP (announced b (successor k))
  (reserve b (addN (successor k) (successor k)))))
.

Definition PrivateLaw : Prop :=
allN (fun b => allN (fun k => iffP (privateChoice b (successor k))
  (reserve b (successor (successor k)))))
.

Definition ReleaseLaw : Prop :=
allN (fun b => both (deny (announced b two)) (iffP (privateChoice b two) (leN six b)))
.

Theorem countLaw : CountLaw.
Proof. exact cardinal. Qed.
Theorem publicLaw : PublicLaw.
Proof. exact posted. Qed.
Theorem privateLaw : PrivateLaw.
Proof. exact unmarked. Qed.
Theorem releaseLaw : ReleaseLaw.
Proof. intro b. exact (conj (publicTwo b) (privateTwo b)). Qed.
