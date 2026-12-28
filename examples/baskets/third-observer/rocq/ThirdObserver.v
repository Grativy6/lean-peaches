From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo ThreeMarks.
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



(* Each mask supplies X labels only. Y1 through Y4 stay fixed. *)
Definition Trio (x y z:N) :=
  In x designs /\ In y designs /\ In z designs /\
  x<>y /\ x<>z /\ y<>z /\
  ~Wins x /\ ~Wins y /\ ~Wins z /\
  ~Wins (N.lor x y) /\ ~Wins (N.lor x z) /\ ~Wins (N.lor y z) /\
  Wins (N.lor (N.lor x y) z).

Theorem pooling_law (x y:N) (w:K) :
    Pick (N.lor x y) w <-> Pick x w \/ Pick y w.
Proof.
  split. exact (union_law x y w). intros [h|h].
  - exact (include_law _ _ (left_law x y) w h).
  - exact (include_law _ _ (right_law x y) w h).
Qed.

Theorem restrict_law (x y:N) (s:Layouts.subset x y=true) (f:Defeat y) : Defeat x.
Proof. destruct f as [p [q [d h]]]. exists p,q,d. exact (less_law _ _ s _ _ _ h). Qed.

Theorem six_law :
    Defeat a /\ Defeat b /\ Defeat c /\ Defeat (N.lor a b) /\ Defeat (N.lor a c) /\ Defeat (N.lor b c).
Proof.
  pose proof (restrict_law (N.lor a b) 255 eq_refl escape18_law) as ab.
  pose proof (restrict_law (N.lor a c) 383 eq_refl escape19_law) as ac.
  pose proof (restrict_law (N.lor b c) 495 eq_refl escape21_law) as bc.
  exact (conj (restrict_law a _ (left_law a b) ab) (conj (restrict_law b _ (right_law a b) ab)
    (conj (restrict_law c _ (right_law a c) ac) (conj ab (conj ac bc))))).
Qed.

Theorem survivor_law : In key designs /\ Wins key /\ Wins joined.
Proof.
  assert (h:Wins key) by exact win19_law.
  split. apply (proj2 (sample_law _)). vm_compute;split;reflexivity.
  exact (conj h (more_law _ _ (proj1 (proj2 winner_law)) h)).
Qed.

Theorem unique_law (m:N) (design:In m designs) (inside:Layouts.subset m joined=true) :
    Survival.Safe 12 (Pick m) Survival.FourY <-> m=key.
Proof.
  split.
  - intro win.
    assert (h:In m (filter (fun t=>Layouts.subset t joined) winners)).
    { apply filter_In. exact (conj (proj1 (only_law _ design) win) inside). }
    rewrite (proj1 winner_law) in h. destruct h as [k|k]. symmetry. exact k. contradiction.
  - intros e. subst m. exact (proj1 (proj2 survivor_law)).
Qed.

Theorem example_law : Trio a b c.
Proof.
  destruct six_law as [A [B [C [AB [AC BC]]]]].
  unfold Trio. split. apply (proj2 (sample_law _));vm_compute;split;reflexivity.
  split. apply (proj2 (sample_law _));vm_compute;split;reflexivity.
  split. apply (proj2 (sample_law _));vm_compute;split;reflexivity.
  split. discriminate. split. discriminate. split. discriminate.
  exact (conj (veto_law _ A) (conj (veto_law _ B) (conj (veto_law _ C)
    (conj (veto_law _ AB) (conj (veto_law _ AC) (conj (veto_law _ BC) (proj2 (proj2 survivor_law)))))))).
Qed.

Theorem cost_law (x y z:N) (ok:Trio x y z) : (7 <= weight (N.lor (N.lor x y) z))%nat.
Proof.
  destruct ok as [i [j [k [ne [_ [_ [_ [_ [_ [lost [_ [_ win]]]]]]]]]]]].
  destruct (proj1 (sample_law _) i) as [lo hx]. destruct (proj1 (sample_law _) j) as [hi hy].
  pose proof (cap_law x y lo hi) as one.
  pose proof (cap_law _ _ one (proj1 (proj1 (sample_law _) k))) as two.
  assert (p:(5 < weight (N.lor x y))%nat).
  { destruct (N.eq_dec x (N.lor x y)) as [eq|diff].
    - assert (g:y<>N.lor x y) by congruence.
      rewrite <-hy. exact (grow_law _ _ hi one (right_law _ _) g).
    - rewrite <-hx. exact (grow_law _ _ lo one (left_law _ _) diff). }
  assert (change:N.lor x y<>N.lor (N.lor x y) z).
  { intros e. apply lost. rewrite e. exact win. }
  pose proof (grow_law _ _ one two (left_law _ _) change). lia.
Qed.

Theorem same_law (x y:N) (p q d:Q)
    (hx:Rival x p q d) (hy:Rival y p q d) : Rival (N.lor x y) p q d.
Proof.
  destruct hx as [u [v [f g]]]. destruct hy as [_ [_ [j _]]].
  refine (conj u (conj v (conj _ g))).
  intros w [r s]. destruct (union_law x y w s) as [i|i].
  - exact (f w (conj r i)).
  - exact (j w (conj r i)).
Qed.

Theorem incompatible_law (p q d:Q) :
    ~(Rival (N.lor a b) p q d /\ Rival (N.lor a c) p q d) /\
    ~(Rival (N.lor a b) p q d /\ Rival (N.lor b c) p q d) /\
    ~(Rival (N.lor a c) p q d /\ Rival (N.lor b c) p q d).
Proof.
  assert (no:~Rival joined p q d).
  { intro h. apply (veto_law joined). exists p,q,d. exact h. exact (proj2 (proj2 survivor_law)). }
  split. intros [i j]. exact (no (same_law _ _ _ _ _ i j)).
  split;intros [i j];exact (no (same_law _ _ _ _ _ i j)).
Qed.

Theorem minimum_law :
    (exists x y z,Trio x y z /\ weight (N.lor (N.lor x y) z)=7%nat) /\
    (forall x y z,Trio x y z -> (7 <= weight (N.lor (N.lor x y) z))%nat).
Proof.
  split. exists a,b,c. split. exact example_law. reflexivity. exact cost_law.
Qed.
