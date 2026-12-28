From Stdlib Require Import Arith PeanoNat Lia ZArith Bool.
Require Import FoldBack SingleWay MeetingBits ReadRoute.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition plusN (a b : nat) := a+b.
Definition nextN (a : nat) := S a.
Definition shape := MeetingBits.shape.
Definition inside (A d:nat) := A<2^d.
Definition exactAt := ReadRoute.agree.
Definition tight := ReadRoute.shared.
Definition ends := ReadRoute.signal.
Definition transfer := ReadRoute.signal.
Definition valid := FoldBack.localOK.
Definition descends := FoldBack.down.
Definition reaches := FoldBack.far.
Definition reflects := FoldBack.reflects.
Definition official A d t l r g :=
  valid t l r g /\ descends d t l g /\ reaches A d t l g.
Definition climbs := SingleWay.rising.
Definition drops := SingleWay.falling.
Definition lastAt := MeetingBits.last.
Definition samePage := MeetingBits.compatible.
Definition lowWord := MeetingBits.code.
Definition base := MeetingBits.family.
Definition paired := FoldBack.paired.
Definition address := ReadRoute.headAt.

Definition Step : nat -> nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun a n r x y w v => both (ltN (tight a r n) w) (both (ltN (tight a r n) v)
 (exactAt x y (tight a r n)))
.

Definition OriginalLaw : Prop :=
allN (fun a => allN (fun n => allN (fun r => allN (fun x => allN (fun y =>
 allN (fun w => allN (fun v => implies (transfer a n r x y w v) (Step a n r x y w v))))))))
.

Definition LocalLaw : Prop :=
allN (fun a => allN (fun n => allN (fun r => allN (fun x => allN (fun y =>
 allN (fun w => allN (fun v => implies (ends a n r x y w v) (Step a n r x y w v))))))))
.

Definition StepsLaw : Prop :=
allN (fun n => both (eqN (tight 138 0 n) (plusN n 4))
  (both (eqN (tight 394 0 n) (nextN n))
    (both (eqN (tight 650 0 n) (nextN n))
      (both (eqN (tight 138 1 n) n) (both (eqN (tight 394 1 n) n) (eqN (tight 650 1 n) n))))))
.

Definition AcrossLaw : Prop :=
allN (fun x => allN (fun y => allN (fun z => allN (fun i => allN (fun j =>
 implies (exactAt x y i) (implies (exactAt y z j) (implies (ltN i j) (exactAt x z i))))))))
.

Definition SwapLaw : Prop :=
allN (fun a => allN (fun m => allN (fun j => allN (fun x => allN (fun y =>
 allN (fun z => allN (fun d => implies (base a) (implies (ltN 40 m)
 (implies (exactAt x y j) (implies (paired (address a m) (plusN j 1) y z)
 (iffP (both (inside (address a m) d) (paired (address a m) d x z))
 (both (leN m d) (leN d j)))))))))))))
.

Definition SplitLaw : Prop :=
allN (fun a => allN (fun n => allN (fun p => allN (fun d =>
 allMap (fun t => allMap (fun l => allMap (fun r => allMap (fun g =>
 implies (shape a n p) (implies (inside a d) (implies (official a d t l r g)
 (reflects a d t l r g)))))))))))
.

Definition BothLaw : Prop :=
allN (fun a => allN (fun d => allMap (fun t => allMap (fun l =>
 allMap (fun r => allMap (fun g => implies (valid t l r g)
 (iffP (reflects a d t l r g) (both (descends d t l g) (reaches a d t l g)))))))))
.

Definition ControlsLaw : Prop :=
allN (fun a => allN (fun d => both (climbs a d) (drops a d)))
.

Definition CenterLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y =>
 allN (fun h => allN (fun d => implies (lowWord a 0 x) (implies (lowWord b 1 y)
 (iffP (samePage h d x y)
 (both (eqN h 10) (both (leN 4 d) (leN d (lastAt a b))))))))))))
.

Definition TenLaw : Prop :=
allN (fun a => allN (fun b => allN (fun x => allN (fun y => allN (fun h =>
 implies (lowWord a 0 x) (implies (lowWord b 1 y) (iffP (samePage h 10 x y)
 (both (eqN h 10) (both (eqN a 138) (eqN b 394))))))))))
.

Definition GridLaw : Prop :=
both (eqN (lastAt 138 138) 7) (both (eqN (lastAt 138 394) 10) (both (eqN (lastAt 138 650) 7)
 (both (eqN (lastAt 394 138) 9) (both (eqN (lastAt 394 394) 7) (both (eqN (lastAt 394 650) 9)
 (both (eqN (lastAt 650 138) 7) (both (eqN (lastAt 650 394) 9) (eqN (lastAt 650 650) 7))))))))
.

Theorem original_law : OriginalLaw.
Proof. exact ReadRoute.boundary. Qed.

Theorem local_law : LocalLaw.
Proof. exact ReadRoute.boundary. Qed.

Theorem steps_law : StepsLaw.
Proof. intro n. unfold both,eqN,tight,shared,nextN,plusN. cbn. lia. Qed.

Theorem across_law : AcrossLaw.
Proof. exact ReadRoute.chain. Qed.

Theorem swap_law : SwapLaw.
Proof. exact ReadRoute.stale. Qed.

Theorem split_law : SplitLaw.
Proof.
  intros a n p d t l r g _ _ [loc pair].
  exact (proj2 (FoldBack.two_legs _ _ _ _ _ _ loc) pair).
Qed.

Theorem both_law : BothLaw.
Proof. exact FoldBack.two_legs. Qed.

Theorem controls_law : ControlsLaw.
Proof. exact SingleWay.controls. Qed.

Theorem center_law : CenterLaw.
Proof. exact MeetingBits.window. Qed.

Theorem ten_law : TenLaw.
Proof.
  intros a b x y h u v. unfold implies,iffP,samePage,both,eqN.
  rewrite (MeetingBits.window _ _ x y h 10 u v).
  destruct u as [[ -> | [ -> | -> ] ] _], v as [[ -> | [ -> | -> ] ] _];
    cbn;lia.
Qed.

Theorem grid_law : GridLaw.
Proof. vm_compute. repeat split;reflexivity. Qed.
