From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames LineItems Interval Position Quotes Routing.
Import ListNotations.

Definition strip := [0;1;2;0;1].
Definition sixMarks := 6.
Definition threeMarks := route 5 2 3.
Definition agreesStrip (tag:nat->nat) :=
  forall i j, i<=5 -> j<=5 -> tag i=tag j ->
    (success welded plate strip i <-> success welded plate strip j) /\
    (success plate welded strip i <-> success plate welded strip j).

Definition WeldLaw : Prop :=
allN (fun i => iffP (success welded plate strip i) (eqN i two))
.

Definition PlateLaw : Prop :=
allN (fun i => iffP (success plate welded strip i) (eqN i three))
.

Definition StripLaw : Prop :=
allMap (fun tag => iffP (agreesStrip tag) (paired welded plate five tag))
.

Definition DelayLaw : Prop :=
both (both (Fits sixMarks three threeMarks) (agreesStrip threeMarks))
  (deny (someMap (fun tag => both (Fits sixMarks two tag) (agreesStrip tag))))
.

Lemma first_pair xs (x:In 0 xs) (y:In 1 xs) : welded xs.
Proof.
  intros i hi. destruct i as [|[|[|i]]].
  - exists 0. split. exact x. split. lia. reflexivity.
  - exists 0. split. exact x. split. lia. reflexivity.
  - exists 1. split. exact y. split. lia. reflexivity.
  - lia.
Qed.
Lemma all_three xs (x:In 0 xs) (y:In 1 xs) (z:In 2 xs) : plate xs.
Proof.
  intros i hi. destruct i as [|[|[|i]]].
  - exists 0. split. exact x. split. lia. reflexivity.
  - exists 1. split. exact y. split. lia. reflexivity.
  - exists 2. split. exact z. split. lia. reflexivity.
  - lia.
Qed.
Theorem weld_law : WeldLaw.
Proof.
  intro i. split.
  - intro ok. pose proof (space_law _ _ _ _ _ (proj1 (proj2 workshop_law)) (proj1 workshop_law) _ _ ok)as h.
    change (2<=i /\ i+3<=5)in h. change(i=2). lia.
  - intro e. change (i=2)in e. subst i.
    split;[apply first_pair|apply all_three];cbn;auto.
Qed.
Theorem plate_law : PlateLaw.
Proof.
  intro i. split.
  - intro ok. pose proof (space_law _ _ _ _ _ (proj1 workshop_law) (proj1 (proj2 workshop_law)) _ _ ok)as h.
    change (3<=i /\ i+2<=5)in h. change(i=3). lia.
  - intro e. change (i=3)in e. subst i.
    split;[apply all_three|apply first_pair];cbn;auto.
Qed.
Theorem strip_law : StripLaw.
Proof.
  intro tag. split.
  - intro h. apply (proj2 (route_law _ _ _ _ _ (proj1 (proj2 workshop_law)) (proj1 workshop_law) 5 tag)).
    split;intros i j live le eq.
    + change (2<=i /\ i+3<=5)in live. assert (e:i=2)by lia.
      assert (y:j=2) by exact (proj1 (weld_law j) (proj1 (proj1 (h i j ltac:(lia) le eq)) (proj2 (weld_law i) e))).
      exact (eq_trans e (eq_sym y)).
    + change (3<=i /\ i+2<=5)in live. assert (e:i=3)by lia.
      assert (y:j=3) by exact (proj1 (plate_law j) (proj1 (proj2 (h i j ltac:(lia) le eq)) (proj2 (plate_law i) e))).
      exact (eq_trans e (eq_sym y)).
  - intros [[a l] [b r]] i j x y eq. split.
    + rewrite <-(l strip eq_refl i x),<-(l strip eq_refl j y),eq. tauto.
    + rewrite <-(r strip eq_refl i x),<-(r strip eq_refl j y),eq. tauto.
Qed.
Theorem delay_law : DelayLaw.
Proof.
  split.
  - split. exact (bounded 5 2 3 (Nat.le_succ_diag_r 2)).
    apply (proj2 (strip_law _)).
    exact (either_law _ _ _ _ _ (proj1 (proj2 workshop_law)) (proj1 workshop_law) (Nat.le_succ_diag_r 2) 5).
  - intros [tag [cap ok]]. apply (proj1 (proj2 (proj2 blind_law))).
    exists tag. exact (conj cap (proj1 (strip_law _ )ok)).
Qed.
