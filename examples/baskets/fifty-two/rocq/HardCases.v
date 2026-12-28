From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo.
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



Definition KeepsThree (m:N) :=
  forall v:K,TileChoice.Three (cut (Pick m) v).

Theorem triple_law (m:N) (member:In m privateRows) : KeepsThree m.
Proof.
  unfold privateRows in member. cbn [In] in member.
  destruct member as [h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|[h|z]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];try contradiction;subst m.
  - exact (remove_law _ _ _ _ _ (select1_law 647%N eq_refl) (select2_law 647%N eq_refl) (select3_law 647%N eq_refl) (select8_law 647%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1159%N eq_refl) (select2_law 1159%N eq_refl) (select3_law 1159%N eq_refl) (select8_law 1159%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1543%N eq_refl) (select2_law 1543%N eq_refl) (select3_law 1543%N eq_refl) (select10_law 1543%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1163%N eq_refl) (select2_law 1163%N eq_refl) (select4_law 1163%N eq_refl) (select8_law 1163%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1673%N eq_refl) (select4_law 1673%N eq_refl) (select8_law 1673%N eq_refl) (select10_law 1673%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1047%N eq_refl) (select2_law 1047%N eq_refl) (select3_law 1047%N eq_refl) (select5_law 1047%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1095%N eq_refl) (select2_law 1095%N eq_refl) (select3_law 1095%N eq_refl) (select7_law 1095%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1107%N eq_refl) (select2_law 1107%N eq_refl) (select5_law 1107%N eq_refl) (select7_law 1107%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 651%N eq_refl) (select2_law 651%N eq_refl) (select4_law 651%N eq_refl) (select8_law 651%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1177%N eq_refl) (select4_law 1177%N eq_refl) (select5_law 1177%N eq_refl) (select8_law 1177%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1233%N eq_refl) (select5_law 1233%N eq_refl) (select7_law 1233%N eq_refl) (select8_law 1233%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1585%N eq_refl) (select5_law 1585%N eq_refl) (select6_law 1585%N eq_refl) (select10_law 1585%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 1633%N eq_refl) (select6_law 1633%N eq_refl) (select7_law 1633%N eq_refl) (select10_law 1633%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 1110%N eq_refl) (select3_law 1110%N eq_refl) (select5_law 1110%N eq_refl) (select7_law 1110%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 678%N eq_refl) (select3_law 678%N eq_refl) (select6_law 678%N eq_refl) (select8_law 678%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 1166%N eq_refl) (select3_law 1166%N eq_refl) (select4_law 1166%N eq_refl) (select8_law 1166%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 1354%N eq_refl) (select4_law 1354%N eq_refl) (select7_law 1354%N eq_refl) (select9_law 1354%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 151%N eq_refl) (select2_law 151%N eq_refl) (select3_law 151%N eq_refl) (select5_law 151%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 279%N eq_refl) (select2_law 279%N eq_refl) (select3_law 279%N eq_refl) (select5_law 279%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 535%N eq_refl) (select2_law 535%N eq_refl) (select3_law 535%N eq_refl) (select5_law 535%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 397%N eq_refl) (select3_law 397%N eq_refl) (select4_law 397%N eq_refl) (select8_law 397%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 781%N eq_refl) (select3_law 781%N eq_refl) (select4_law 781%N eq_refl) (select9_law 781%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 403%N eq_refl) (select2_law 403%N eq_refl) (select5_law 403%N eq_refl) (select8_law 403%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 787%N eq_refl) (select2_law 787%N eq_refl) (select5_law 787%N eq_refl) (select9_law 787%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select1_law 665%N eq_refl) (select4_law 665%N eq_refl) (select5_law 665%N eq_refl) (select8_law 665%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 406%N eq_refl) (select3_law 406%N eq_refl) (select5_law 406%N eq_refl) (select8_law 406%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 790%N eq_refl) (select3_law 790%N eq_refl) (select5_law 790%N eq_refl) (select9_law 790%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 714%N eq_refl) (select4_law 714%N eq_refl) (select7_law 714%N eq_refl) (select8_law 714%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 1178%N eq_refl) (select4_law 1178%N eq_refl) (select5_law 1178%N eq_refl) (select8_law 1178%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select2_law 1234%N eq_refl) (select5_law 1234%N eq_refl) (select7_law 1234%N eq_refl) (select8_law 1234%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
  - exact (remove_law _ _ _ _ _ (select3_law 668%N eq_refl) (select4_law 668%N eq_refl) (select5_law 668%N eq_refl) (select8_law 668%N eq_refl) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))).
Qed.

Theorem hard_law (m:N) (hm:In m privateRows) :
    In m designs /\ ~Wins m /\ (forall b,In b privateRows -> m<>b -> Wins (N.lor m b)).
Proof.
  pose proof (proj1 (forallb_forall _ _) separation_law m hm) as z.
  apply andb_true_iff in z. destruct z as [k h]. apply andb_true_iff in k.
  destruct k as [k g]. apply andb_true_iff in k. destruct k as [lo f]. apply N.ltb_lt in lo.
  split. apply filter_In. exact (conj (proj2 (grid_law m) lo) f).
  split. exact (veto_law m (below_law _ g)).
  intros b hb ne. apply forallb_forall with (x:=b) in h;[|assumption].
  apply orb_true_iff in h. destruct h as [k|k]. apply N.eqb_eq in k. contradiction. exact (above_law _ k).
Qed.

Definition Path := (Q*(Q*Q))%type.
Definition Spoils (m:N) (r:Path) :=
  Allowed (fst r) (fst (snd r)) (snd (snd r)) /\ ~Hyper (fst r) (fst (snd r)) (snd (snd r)) /\
  ((exists v,RecordX 12 (cut (Pick m) v) (fst r) (snd (snd r)) /\ RecordY 12 Survival.FourY (fst (snd r)) (snd (snd r))) \/
   (exists v,RecordX 12 (Pick m) (fst r) (snd (snd r)) /\ RecordY 12 (cut Survival.FourY v) (fst (snd r)) (snd (snd r)))).

Theorem retained_law (m:N) (hm:In m privateRows) (r:Path) (bad:Spoils m r) :
    RecordX 12 (Pick m) (fst r) (snd (snd r)) /\
    exists v,RecordY 12 (cut Survival.FourY v) (fst (snd r)) (snd (snd r)).
Proof.
  destruct bad as [leg [no [[v [xs ys]]|[v [xs ys]]]]].
  - assert (t:EveryY Survival.FourY) by (unfold EveryY,Survival.FourY;repeat split;auto).
    exfalso. exact (no (enough_law 12 (ltac:(lia)) _ _ (HardCases.triple_law m hm v) t _ _ _ leg xs ys)).
  - split. exact xs. exists v. exact ys.
Qed.

Theorem distinct_law (m n:N) (hm:In m privateRows) (hn:In n privateRows)
    (r:Path) (left:Spoils m r) (right:Spoils n r) : m=n.
Proof.
  destruct (retained_law m hm r left) as [a [u b]].
  pose proof (proj1 (retained_law n hn r right)) as c.
  destruct (N.eq_dec m n) as [z|ne]. exact z.
  pose proof (proj2 (proj2 (hard_law m hm)) n hn ne) as good.
  exfalso. apply (proj1 (proj2 left)).
  apply (proj2 good u _ _ _ (proj1 left));[|exact b].
  intros w [i j]. destruct (union_law m n w j) as [g|g].
  - exact (a w (conj i g)).
  - exact (c w (conj i g)).
Qed.
