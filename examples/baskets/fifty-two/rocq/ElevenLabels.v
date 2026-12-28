From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo HardCases ThirtyOne.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).



Definition code (m:N) : N :=
  ((if N.testbit m 0 then 1 else 0) +
   (if N.testbit m 1 then 2 else 0) +
   (if N.testbit m 2 then 4 else 0) +
   (if N.testbit m 3 then 8 else 0) +
   (if N.testbit m 4 then 16 else 0) +
   (if N.testbit m 5 then 32 else 0) +
   (if N.testbit m 6 then 64 else 0) +
   (if N.testbit m 7 then 128 else 0) +
   (if N.testbit m 8 then 256 else 0) +
   (if N.testbit m 9 then 512 else 0) +
   (if N.testbit m 10 then 1024 else 0))%N.
Definition population (m:N) : nat :=
  ((if N.testbit m 0 then 1 else 0) +
   (if N.testbit m 1 then 1 else 0) +
   (if N.testbit m 2 then 1 else 0) +
   (if N.testbit m 3 then 1 else 0) +
   (if N.testbit m 4 then 1 else 0) +
   (if N.testbit m 5 then 1 else 0) +
   (if N.testbit m 6 then 1 else 0) +
   (if N.testbit m 7 then 1 else 0) +
   (if N.testbit m 8 then 1 else 0) +
   (if N.testbit m 9 then 1 else 0) +
   (if N.testbit m 10 then 1 else 0))%nat.

Theorem check_law : forallb (fun m=>N.eqb (code m) m && Nat.eqb (population m) (weight m) &&
    Bool.eqb (N.testbit m 4) (subset 16 m) && Bool.eqb (N.testbit m 10) (subset 1024 m)) grid=true.
Proof. vm_compute. reflexivity. Qed.

Theorem readback_law (m:N) (h:(m<2048)%N) :
    code m=m /\ population m=weight m /\ N.testbit m 4=subset 16 m /\ N.testbit m 10=subset 1024 m.
Proof.
  pose proof (proj1 (forallb_forall _ _) check_law m (proj2 (grid_law m) h)) as z.
  rewrite !andb_true_iff in z. destruct z as [[[a b] c] d].
  apply N.eqb_eq in a. apply Nat.eqb_eq in b. apply Bool.eqb_prop in c,d. tauto.
Qed.

Theorem positions_law (m:N) :
    (Pick m 1 <-> N.testbit m 0=true) /\
    (Pick m 3 <-> N.testbit m 1=true) /\
    (Pick m 5 <-> N.testbit m 2=true) /\
    (Pick m 7 <-> N.testbit m 3=true) /\
    (Pick m 9 <-> N.testbit m 4=true) /\
    (Pick m 11 <-> N.testbit m 5=true) /\
    (Pick m 13 <-> N.testbit m 6=true) /\
    (Pick m 15 <-> N.testbit m 7=true) /\
    (Pick m 17 <-> N.testbit m 8=true) /\
    (Pick m 19 <-> N.testbit m 9=true) /\
    (Pick m 21 <-> N.testbit m 10=true).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 1 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 2 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 3 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 4 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 5 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 6 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 7 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 8 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 9 right. left. split;[assumption|reflexivity].
  - unfold Pick. split.
    + intros [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [ [p q] | [[p q]|[p q]] ] ] ] ] ] ] ] ] ];first [assumption|exfalso;lra].
    + intros h. do 10 right. split;[assumption|reflexivity].
Qed.

Theorem injective_law (a b:N) (ha:(a<2048)%N) (hb:(b<2048)%N)
    (same:forall w,Pick a w <-> Pick b w) : a=b.
Proof.
  destruct (positions_law a) as [f0 [f1 [f2 [f3 [f4 [f5 [f6 [f7 [f8 [f9 f10]]]]]]]]]].
  destruct (positions_law b) as [g0 [g1 [g2 [g3 [g4 [g5 [g6 [g7 [g8 [g9 g10]]]]]]]]]].
  assert (aux:forall p q:bool,(p=true <-> q=true) -> p=q) by (intros [] [];simpl;intuition congruence).
  pose proof (aux _ _ (iff_trans (iff_sym f0) (iff_trans (same 1) g0))) as h0.
  pose proof (aux _ _ (iff_trans (iff_sym f1) (iff_trans (same 3) g1))) as h1.
  pose proof (aux _ _ (iff_trans (iff_sym f2) (iff_trans (same 5) g2))) as h2.
  pose proof (aux _ _ (iff_trans (iff_sym f3) (iff_trans (same 7) g3))) as h3.
  pose proof (aux _ _ (iff_trans (iff_sym f4) (iff_trans (same 9) g4))) as h4.
  pose proof (aux _ _ (iff_trans (iff_sym f5) (iff_trans (same 11) g5))) as h5.
  pose proof (aux _ _ (iff_trans (iff_sym f6) (iff_trans (same 13) g6))) as h6.
  pose proof (aux _ _ (iff_trans (iff_sym f7) (iff_trans (same 15) g7))) as h7.
  pose proof (aux _ _ (iff_trans (iff_sym f8) (iff_trans (same 17) g8))) as h8.
  pose proof (aux _ _ (iff_trans (iff_sym f9) (iff_trans (same 19) g9))) as h9.
  pose proof (aux _ _ (iff_trans (iff_sym f10) (iff_trans (same 21) g10))) as h10.
  assert (z:code a=code b).
  { unfold code. rewrite h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10. reflexivity. }
  rewrite (proj1 (readback_law a ha)),(proj1 (readback_law b hb)) in z. exact z.
Qed.
