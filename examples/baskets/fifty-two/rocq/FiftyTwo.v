From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV.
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



Theorem negatives_law (m:N) (mem:In m maximal) : Defeat m.
Proof.
  unfold maximal in mem. cbn [In] in mem.
  destruct mem as [h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|z]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try contradiction;subst m.
  - exact escape1_law.
  - exact escape2_law.
  - exact escape3_law.
  - exact escape4_law.
  - exact escape5_law.
  - exact escape6_law.
  - exact escape7_law.
  - exact escape8_law.
  - exact escape9_law.
  - exact escape10_law.
  - exact escape11_law.
  - exact escape12_law.
  - exact escape13_law.
  - exact escape14_law.
  - exact escape15_law.
  - exact escape16_law.
  - exact escape17_law.
  - exact escape18_law.
  - exact escape19_law.
  - exact escape20_law.
  - exact escape21_law.
  - exact escape22_law.
  - exact escape23_law.
  - exact escape24_law.
  - exact escape25_law.
  - exact escape26_law.
  - exact escape27_law.
  - exact escape28_law.
  - exact escape29_law.
  - exact escape30_law.
  - exact escape31_law.
Qed.

Theorem above_law (m:N) (h:containsWinner m=true) : Wins m.
Proof.
  unfold containsWinner in h. apply existsb_exists in h.
  destruct h as [s [t u]]. exact (more_law _ _ u (winners_law s t)).
Qed.

Theorem below_law (m:N) (h:covered m=true) : Defeat m.
Proof.
  unfold covered in h. apply existsb_exists in h. destruct h as [s [t u]].
  destruct (negatives_law s t) as [p [q [d c]]].
  exists p,q,d. exact (less_law _ _ u _ _ _ c).
Qed.

Theorem entire_law (m:N) (h:(m<2048)%N) :
    (Wins m <-> containsWinner m=true) /\ (~Wins m <-> covered m=true) /\
    (~Wins m <-> Defeat m).
Proof.
  pose proof (above_law m) as pos. pose proof (below_law m) as neg.
  pose proof (veto_law m) as forbid. pose proof (partition_law m h). tauto.
Qed.

Theorem only_law (m:N) (h:In m designs) :
    Survival.Safe 12 (Pick m) Survival.FourY <-> In m winners.
Proof.
  destruct (proj1 (sample_law m) h) as [lo w].
  exact (iff_trans (proj1 (entire_law m lo)) (fifth_law m lo w)).
Qed.

Theorem count_law (test:N->bool)
    (correct:forall m,In m designs -> (test m=true <-> Wins m)) :
    length (filter test designs)=52%nat.
Proof.
  assert (same:forall l:list N,(forall x, In x l -> In x designs) ->
     filter test l=filter containsWinner l).
  { intros l. induction l as [|m l ih]. reflexivity.
    intros sub. assert (h:In m designs) by (apply sub;left;reflexivity).
    pose proof (correct m h) as a.
    pose proof (proj1 (entire_law m (proj1 (proj1 (sample_law m) h)))) as b.
    assert (e:test m=containsWinner m) by (destruct (test m),(containsWinner m);intuition congruence).
    cbn [filter]. rewrite e,(ih (ltac:(intros;apply sub;right;assumption))). reflexivity. }
  rewrite (same designs (ltac:(auto))). exact (proj1 (proj2 totals_law)).
Qed.

Theorem classification_law :
    NoDup designs /\ length designs=462%nat /\ NoDup winners /\ length winners=52%nat /\
    (forall m, In m designs -> (Survival.Safe 12 (Pick m) Survival.FourY <-> In m winners)) /\
    (forall m, In m designs -> (~In m winners -> Defeat m)) /\
    length (filter covered designs)=410%nat /\
    length (filter (subset 16) winners)=17%nat /\ length (filter (subset 1024) winners)=42%nat.
Proof.
  refine (conj distinct_law (conj (proj1 totals_law) (conj (proj1 (proj2 table_law))
    (conj (proj1 table_law) (conj only_law (conj _ (conj (proj2 (proj2 totals_law)) frequencies_law))))))).
  intros m h miss. apply (proj1 (proj2 (proj2 (entire_law m (proj1 (proj1 (sample_law m) h)))))).
  intros w. exact (miss (proj1 (only_law m h) w)).
Qed.
