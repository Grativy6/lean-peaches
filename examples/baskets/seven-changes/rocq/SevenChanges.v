From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation p1 := (ClockAlgebra.p1 R Rplus Rmult).
Local Abbreviation p2 := (ClockAlgebra.p2 R Rplus Rmult).
Local Abbreviation p3 := (ClockAlgebra.p3 R Rplus Rmult).
Local Abbreviation p4 := (ClockAlgebra.p4 R Rplus Rmult).
Local Abbreviation m0 := (ClockAlgebra.m0 R Rmult).
Local Abbreviation m1 := (ClockAlgebra.m1 R Rplus Rmult).
Local Abbreviation m2 := (ClockAlgebra.m2 R Rplus Rmult).
Local Abbreviation m3 := (ClockAlgebra.m3 R Rplus Rmult).
Local Abbreviation m4 := (ClockAlgebra.m4 R Rmult).
Local Abbreviation mix := (ClockAlgebra.mix R Rmult Rminus).

Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation pairing := (ImageForm.pairing R Rplus Rmult Rminus).
Local Abbreviation equation := (ImageForm.equation R Rplus Rmult Rminus).
Local Abbreviation fullDet := (ImageForm.fullDet R Rplus Rmult Rminus).
Local Abbreviation partDisc := (ImageForm.partDisc R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).

Local Abbreviation step := (ThreeKnots.step R Rplus Rmult).
Local Abbreviation turn := (ThreeKnots.turn R Rplus Rmult Rminus).
Local Abbreviation curve := (ThreeKnots.curve R Rplus Rmult Rminus).
Local Abbreviation line := (ThreeKnots.line R Rplus Rmult).



Definition slots (a b c d:K) (i:nat) := match i with
  | O => a
  | S O => b
  | S (S O) => c
  | _ => d
  end.

Theorem layout_law :
    exists x y:nat->K, Menu 3 4 x y /\
      wave 10 originX base (x 0%nat)=1 /\ wave 10 originX base (x 1%nat)=9 /\ wave 10 originX base (x 2%nat)=21 /\
      wave 10 originY base (y 0%nat)=9 /\ wave 10 originY base (y 1%nat)=11 /\
      wave 10 originY base (y 2%nat)=13 /\ wave 10 originY base (y 3%nat)=15.
Proof.
  destruct (selection_law _ _ _ _ (complete_law 8)) as [h0 [h1 [h2 [j0 [j1 [j2 j3]]]]]].
  destruct (instant_law _ _ _ _ _ h0) as [a [al [ah aw]]].
  destruct (instant_law _ _ _ _ _ h1) as [b [bl [bh bw]]].
  destruct (instant_law _ _ _ _ _ h2) as [c [cl [ch cw]]].
  destruct (instant_law _ _ _ _ _ j0) as [r [rl [rh rw]]].
  destruct (instant_law _ _ _ _ _ j1) as [s [sl [sh sw]]].
  destruct (instant_law _ _ _ _ _ j2) as [t [tl [th tw]]].
  destruct (instant_law _ _ _ _ _ j3) as [u [ul [uh uw]]].
  destruct parent_law as [_ [xp yp]].
  pose proof (order_law _ xp _ _ bl ah (ltac:(lra))) as ab.
  pose proof (order_law _ xp _ _ cl bh (ltac:(lra))) as bc.
  pose proof (order_law _ yp _ _ sl rh (ltac:(lra))) as rs.
  pose proof (order_law _ yp _ _ tl sh (ltac:(lra))) as st.
  pose proof (order_law _ yp _ _ ul th (ltac:(lra))) as tu.
  exists (slots a b c c),(slots r s t u). split.
  - unfold Menu,Times. repeat apply conj.
    + intros i hi. destruct i as [|[|[|i]]];cbn [slots];first [lia|split;assumption].
    + intros i j h k. destruct i as [|[|[|i]]],j as [|[|[|j]]];cbn [slots];first [lia|lra].
    + intros i hi. destruct i as [|[|[|[|i]]]];cbn [slots];first [lia|split;assumption].
    + intros i j h k. destruct i as [|[|[|[|i]]]],j as [|[|[|[|j]]]];cbn [slots];first [lia|lra].
    + intros i hi. destruct i as [|[|[|i]]];cbn [slots];try lia;unfold XWall;tauto.
    + intros i hi. destruct i as [|[|[|[|i]]]];cbn [slots];try lia;unfold YWall;tauto.
  - cbn [slots]. repeat split;assumption.
Qed.

Theorem obtain_law (n limit:nat) (hn:(8<=n)%nat) (hl:(7<=limit)%nat) : Possible n limit.
Proof.
  destruct layout_law as [x [y [r [a [b [c [e [f [g h]]]]]]]]].
  exists 3%nat,4%nat,x,y. split. lia. split. exact r.
  intros p q d ok hx hy. apply (ThreeX.image_law n hn p q d ok).
  unfold Seven. repeat apply conj.
  - rewrite <-a. apply hx;lia.
  - rewrite <-b. apply hx;lia.
  - rewrite <-c. apply hx;lia.
  - rewrite <-e. apply hy;lia.
  - rewrite <-f. apply hy;lia.
  - rewrite <-g. apply hy;lia.
  - rewrite <-h. apply hy;lia.
Qed.

Theorem minimum_law (n limit:nat) : Possible n limit <-> (8<=n)%nat /\ (7<=limit)%nat.
Proof. split. exact (cost_law n limit). intros [a b]. exact (obtain_law n limit a b). Qed.
