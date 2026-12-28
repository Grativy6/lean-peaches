From Stdlib Require Import List Reals Arith.
Require ArrowFrame ArrowLabels ArrowCode ArrowCorners ArrowMenus ArrowTree.
Local Open Scope nat_scope.
Definition Names := list nat.
Definition allN (p:nat->Prop) := forall i,p i.
Definition someN (p:nat->Prop) := exists i,p i.
Definition allL (p:Names->Prop) := forall xs,p xs.
Definition someL (p:Names->Prop) := exists xs,p xs.
Definition given (p q:Prop) := p->q.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition eqN (x y:nat) := x=y.
Definition leN (x y:nat) := x<=y.
Definition ltN (x y:nat) := x<y.
Definition either (p q:Prop) := p \/ q.
Definition neN (x y:nat) := x<>y.
Definition addN (x y:nat) := x+y.
Definition mulN (x y:nat) := x*y.
Definition power (k:nat) := 2^k.
Definition len := @length nat.
Definition nodup := @NoDup nat.
Definition containsN := @In nat.
Definition rangeN := seq 0.
Definition nilN := @nil nat.
Definition consN := @cons nat.
Definition isClear m i := Nat.testbit m i=false.
Definition splitAt q i j := Nat.testbit q i <> Nat.testbit q j.
Definition Pt := ArrowFrame.space.
Definition Shot := ArrowLabels.label.
Definition someP (p:Pt->Prop) := exists x,p x.
Definition allP (p:Pt->Prop) := forall x,p x.
Definition allS (p:Shot->Prop) := forall t,p t.
Definition frame := ArrowFrame.frame.
Definition named := ArrowCode.masks.
Definition tetra := ArrowCode.tet.
Definition nArrows := length ArrowCode.arrows.
Definition inFrame (t:Shot) := In t ArrowCode.arrows.
Definition hits := ArrowCode.chosen.
Definition eqP (x y:Pt) := x=y.
Definition minusP := ArrowFrame.sub.
Definition origin a b := ArrowLabels.actual a b ArrowCode.center.
Definition lengthOK a b t := ArrowFrame.norm (ArrowLabels.actual a b t) = (ArrowFrame.target/144)%R.
Definition positive := (0<ArrowFrame.target/144)%R.
Definition position m := ArrowFrame.mul (1/12)%R (ArrowLabels.plain (ArrowCorners.corner m)).
Definition Plan := ArrowTree.tree.
Definition allT (p:Plan->Prop) := forall t,p t.
Definition stopQ := ArrowTree.stop.
Definition askQ := ArrowTree.ask.
Definition solves p t xs := ArrowTree.solves p t xs=true.
Definition depth := ArrowTree.depth.
Definition bill := ArrowTree.bill.

Definition lengths : Pt -> Pt -> Prop :=
  fun a b => allS (fun t => given (inFrame t) (lengthOK a b t))
.

Definition correct : Pt -> Pt -> nat -> Prop :=
  fun a b m => eqP (minusP (hits a b m) (origin a b)) (position m)
.

Definition legal : nat -> Prop :=
  fun m => both (ltN 0 m) (ltN m 4096)
.

Definition addsLoop : nat -> nat -> Prop :=
  fun m n => both (ltN m 64) (eqN n (addN m 4032))
.

Definition coincidences : nat -> nat -> Prop :=
  fun m n => either (eqN m n) (either (addsLoop m n) (either (addsLoop n m)
    (either (both (eqN m 1349) (eqN n 2746)) (both (eqN m 2746) (eqN n 1349)))))
.

Definition safe : Names -> nat -> Prop :=
  fun lost m => allN (fun i => given (containsN i lost) (given (ltN i 12) (isClear m i)))
.

Definition reachable : Pt -> Pt -> Names -> nat -> Prop :=
  fun a b lost m => someN (fun n => both (ltN 0 n) (both (ltN n 4096)
    (both (safe lost n) (eqP (hits a b m) (hits a b n)))))
.

Definition twoGone : Pt -> Pt -> nat -> nat -> nat -> Prop :=
  fun a b m i j => reachable a b (consN i (consN j nilN)) m
.

Definition fixed : nat -> Names -> Prop :=
  fun n qs => both (allN (fun q => given (containsN q qs) (containsN q named)))
    (allN (fun i => given (ltN i n) (allN (fun j => given (ltN j n) (given (neN i j)
      (someN (fun q => both (containsN q qs) (splitAt q i j))))))))
.

Definition five : Names :=
  consN 2375 (consN 2405 (consN 1424 (consN 2747 (consN 31 nilN))))
.

Definition guide : Plan :=
  askQ 2405 (askQ 2747 (askQ 2375 (askQ 31 stopQ stopQ) stopQ) (askQ 1424 stopQ (askQ 31 stopQ stopQ)))
    (askQ 1424 (askQ 2747 (askQ 31 stopQ stopQ) stopQ) (askQ 31 (askQ 2375 stopQ stopQ) (askQ 2747 stopQ stopQ)))
.

Definition OriginalLaw : Prop :=
  someP (fun a => someP (fun b => both (lengths a b)
    (allN (fun m => given (containsN m named) (both (ltN 0 m)
      (both (ltN m 4096) (correct a b m)))))))
.

Definition RegisterLaw : Prop :=
  both (eqN (len named) 50) (both (nodup named) (both (eqN nArrows 12) positive))
.

Definition RealizedLaw : Prop :=
  someP (fun a => someP (fun b => frame a b))
.

Definition UniformLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    lengths a b)))
.

Definition StableLaw : Prop :=
  allP (fun a => allP (fun b => allN (fun m =>
    given (containsN m named) (
    both (legal m) (correct a b m)))))
.

Definition DistinctLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => given (containsN m named) (allN (fun n =>
    given (containsN n named) (
    iffP (eqP (hits a b m) (hits a b n)) (eqN m n))))))))
.

Definition AliasesLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => allN (fun n => given (ltN m 4096) (
    given (ltN n 4096) (
    iffP (eqP (hits a b m) (hits a b n)) (coincidences m n))))))))
.

Definition SurvivalLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allL (fun lost => allN (fun m => given (containsN m named) (
    iffP (reachable a b lost m) (safe lost m)))))))
.

Definition SingleLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => given (containsN m named) (allN (fun i =>
    given (ltN i 13) (
    iffP (reachable a b (consN i nilN) m) (isClear m i))))))))
.

Definition BlindLaw : Prop :=
  allP (fun a => allP (fun b => given (frame a b) (
    allN (fun m => given (containsN m named) (
    both (iffP (twoGone a b m 6 7) (twoGone a b m 8 9))
    (iffP (twoGone a b m 6 7) (twoGone a b m 10 11)))))))
.

Definition FiveLaw : Prop :=
  both (fixed 13 five) (eqN (len five) 5)
.

Definition NecessaryLaw : Prop :=
  allL (fun qs => given (fixed 12 qs) (
    someN (fun q => both (containsN q qs) (containsN q tetra))))
.

Definition MinimumLaw : Prop :=
  allL (fun qs => given (fixed 12 qs) (
    leN 5 (len qs)))
.

Definition GuideLaw : Prop :=
  both (solves named guide (rangeN 13)) (both (solves five guide (rangeN 13))
    (both (eqN (depth guide) 4) (eqN (bill guide (rangeN 13)) 49)))
.

Definition CapacityLaw : Prop :=
  allL (fun p => allT (fun t => allL (fun xs =>
    given (solves p t xs) (
    leN (len xs) (power (depth t))))))
.

Definition PriceLaw : Prop :=
  allL (fun p => allT (fun t => allL (fun xs =>
    allN (fun k => given (solves p t xs) (
    leN (mulN (addN k 1) (len xs)) (addN (bill t xs) (power k)))))))
.

Definition OptimalLaw : Prop :=
  allT (fun t => given (solves named t (rangeN 13)) (
    both (leN 4 (depth t)) (leN 49 (bill t (rangeN 13)))))
.

Theorem original_law : OriginalLaw.
Proof.
  exact ArrowCorners.all_corners_real.
Qed.

Theorem register_law : RegisterLaw.
Proof.
  exact ArrowCorners.register.
Qed.

Theorem realized_law : RealizedLaw.
Proof.
  exact ArrowFrame.realized.
Qed.

Theorem uniform_law : UniformLaw.
Proof.
  exact ArrowCorners.every.
Qed.

Theorem stable_law : StableLaw.
Proof.
  intros a b m h. destruct (ArrowAliases.listed m h) as [x [y _]].
  exact (conj (conj x (Nat.lt_trans m 4032 4096 y (proj1 (Nat.ltb_lt 4032 4096) eq_refl))) (ArrowCorners.centered a b m h)).
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intros a b f m h n g;exact (ArrowCorners.different a b m n f h g).
Qed.

Theorem aliases_law : AliasesLaw.
Proof.
  intros a b f m n x y;exact (ArrowAliases.coincide a b m n f x y).
Qed.

Theorem survival_law : SurvivalLaw.
Proof.
  intros a b f lost m h;exact (ArrowAliases.survives a b lost m f h).
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros a b f m h i u;exact (ArrowCorners.response a b m i f h u).
Qed.

Theorem blind_law : BlindLaw.
Proof.
  intros a b f m h;exact (ArrowCorners.blind a b m f h).
Qed.

Theorem five_law : FiveLaw.
Proof.
  exact ArrowMenus.five.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  exact ArrowMenus.compulsory.
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  exact ArrowMenus.minimum.
Qed.

Theorem guide_law : GuideLaw.
Proof.
  exact ArrowTree.visit.
Qed.

Theorem capacity_law : CapacityLaw.
Proof.
  exact ArrowTree.capacity.
Qed.

Theorem price_law : PriceLaw.
Proof.
  exact ArrowTree.price.
Qed.

Theorem optimal_law : OptimalLaw.
Proof.
  intros t s;exact (conj (ArrowTree.worst t s) (ArrowTree.average t s)).
Qed.
