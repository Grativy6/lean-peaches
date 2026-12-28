From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts.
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



Definition Pick (m:N) (w:K) :=
  (N.testbit m 0%N = true /\ w=1) \/
  (N.testbit m 1%N = true /\ w=3) \/
  (N.testbit m 2%N = true /\ w=5) \/
  (N.testbit m 3%N = true /\ w=7) \/
  (N.testbit m 4%N = true /\ w=9) \/
  (N.testbit m 5%N = true /\ w=11) \/
  (N.testbit m 6%N = true /\ w=13) \/
  (N.testbit m 7%N = true /\ w=15) \/
  (N.testbit m 8%N = true /\ w=17) \/
  (N.testbit m 9%N = true /\ w=19) \/
  (N.testbit m 10%N = true /\ w=21).

Definition Wins (m:N) := Survival.Safe 12 (Pick m) Survival.FourY.
Definition Rival (m:N) (p q d:Q) :=
  Allowed p q d /\ Oval p q d /\ RecordX 12 (Pick m) p d /\
    RecordY 12 (cut Survival.FourY 15) q d.
Definition Defeat (m:N) := exists p q d,Rival m p q d.

Theorem include_law (a b:N) (z:Layouts.subset a b=true) (w:K) (g:Pick a w) : Pick b w.
Proof.
  unfold Pick. destruct g as [[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[u e]]]]]]]]]]].
  - left. exact (conj (bit_law _ _ _ z u) e).
  - do 1 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 2 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 3 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 4 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 5 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 6 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 7 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 8 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 9 right. left. exact (conj (bit_law _ _ _ z u) e).
  - do 10 right. exact (conj (bit_law _ _ _ z u) e).
Qed.

Theorem union_law (a b:N) (w:K) (h:Pick (N.lor a b) w) : Pick a w \/ Pick b w.
Proof.
  unfold Pick. destruct h as [[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[[u e]|[u e]]]]]]]]]]];rewrite N.lor_spec in u;apply orb_true_iff in u.
  - destruct u as [v|v].
    + left. left. exact (conj v e).
    + right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 1 right. left. exact (conj v e).
    + right. do 1 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 2 right. left. exact (conj v e).
    + right. do 2 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 3 right. left. exact (conj v e).
    + right. do 3 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 4 right. left. exact (conj v e).
    + right. do 4 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 5 right. left. exact (conj v e).
    + right. do 5 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 6 right. left. exact (conj v e).
    + right. do 6 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 7 right. left. exact (conj v e).
    + right. do 7 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 8 right. left. exact (conj v e).
    + right. do 8 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 9 right. left. exact (conj v e).
    + right. do 9 right. left. exact (conj v e).
  - destruct u as [v|v].
    + left. do 10 right. exact (conj v e).
    + right. do 10 right. exact (conj v e).
Qed.

Theorem more_law (a b:N) (h:Layouts.subset a b=true) (ok:Wins a) : Wins b.
Proof.
  split.
  - intros v p q d z f g. apply (proj1 ok v p q d z). intros w [i [j k]].
    exact (f w (conj i (conj (include_law a b h w j) k))). exact g.
  - intros v p q d z f g. apply (proj2 ok v p q d z). intros w [i j].
    exact (f w (conj i (include_law a b h w j))). exact g.
Qed.

Theorem less_law (a b:N) (h:Layouts.subset a b=true) (p q d:Q) (bad:Rival b p q d) :
    Rival a p q d.
Proof.
  destruct bad as [z [ok [f g]]]. refine (conj z (conj ok (conj _ g))).
  intros w [i j]. exact (f w (conj i (include_law a b h w j))).
Qed.

Theorem veto_law (m:N) (bad:Defeat m) : ~Wins m.
Proof.
  destruct bad as [p [q [d [k [h [f g]]]]]]. intros z.
  pose proof (proj2 (proj2 z 15 p q d k f g)) as e. destruct h. lra.
Qed.

Theorem remove_law (X:K->Prop) (a b c d:K) (u:Use X a) (v:Use X b) (w:Use X c)
    (t:Use X d) (e:a+2<=b) (f:b+2<=c) (g:c+2<=d) (j:K) :
    TileChoice.Three (cut X j).
Proof.
  assert (k:forall r:K,Use X r->r<>j->Use (cut X j) r) by
    (intros r [i o] z;exact (conj i (conj o z))).
  destruct (Req_dec a j) as [h|h].
  - exists b,c,d. split. apply k;[exact v|lra]. split. apply k;[exact w|lra]. split. apply k;[exact t|lra]. split;lra.
  - destruct (Req_dec b j) as [l|l].
    + exists a,c,d. split. exact (k a u h). split. apply k;[exact w|lra]. split. apply k;[exact t|lra]. split;lra.
    + destruct (Req_dec c j) as [p|p].
      * exists a,b,d. split. exact (k a u h). split. exact (k b v l). split. apply k;[exact t|lra]. split;lra.
      * exists a,b,c. exact (conj (k a u h) (conj (k b v l) (conj (k c w p) (conj e f)))).
Qed.

Theorem readY_law (q d:Q) (leg:Legal d) (rise:Rising q d) (frame:Frame d)
    (v:K) (keep:RecordY 12 (cut Survival.FourY v) q d) : North q d.
Proof.
  assert (h:0<qa d) by (pose proof (leg 0 (ltac:(lra)) (ltac:(lra))) as hh;unfold ClockAlgebra.val in hh;lra).
  destruct keep as [a [b [c e]]].
  pose proof (ExactCell.read_law originY q d (proj2 (proj2 parent_law)) leg rise) as y.
  pose (y1:=fun z:9<>v=>y _ _ sourceY1_law (a (@conj (Survival.FourY 9) (9<>v) (ltac:(unfold Survival.FourY;auto)) z))).
  pose (y2:=fun z:11<>v=>y _ _ sourceY2_law (b (@conj (Survival.FourY 11) (11<>v) (ltac:(unfold Survival.FourY;auto)) z))).
  pose (y3:=fun z:13<>v=>y _ _ sourceY3_law (c (@conj (Survival.FourY 13) (13<>v) (ltac:(unfold Survival.FourY;auto)) z))).
  pose (y4:=fun z:15<>v=>y _ _ sourceY4_law (e (@conj (Survival.FourY 15) (15<>v) (ltac:(unfold Survival.FourY;auto)) z))).
  destruct (Req_dec 9 v) as [l|l].
  - exact (north1_law q d h frame (y2 (ltac:(lra))) (y3 (ltac:(lra))) (y4 (ltac:(lra)))).
  - destruct (Req_dec 11 v) as [r|r].
    + exact (north2_law q d h frame (y1 l) (y3 (ltac:(lra))) (y4 (ltac:(lra)))).
    + destruct (Req_dec 13 v) as [t|t].
      * exact (north3_law q d h frame (y1 l) (y2 r) (y4 (ltac:(lra)))).
      * exact (north4_law q d h frame (y1 l) (y2 r) (y3 t)).
Qed.

Theorem ready_law (m:N) (a b c e:K)
    (A:Use (Pick m) a) (B:Use (Pick m) b) (C:Use (Pick m) c) (E:Use (Pick m) e)
    (x:a+2<=b) (y:b+2<=c) (z:c+2<=e)
    (cert:forall p d:Q, Legal d -> Rising p d -> RecordX 12 (Pick m) p d -> Frame d /\ East p d) :
    Wins m.
Proof.
  split.
  - intros v. apply (enough_law 12 (ltac:(lia)) _ _ (remove_law _ a b c e A B C E x y z v)).
    unfold EveryY,Survival.FourY. repeat split;auto.
  - intros v p q d ok hx hy.
    destruct (cert p d (proj1 ok) (proj1 (proj2 ok)) hx) as [t r].
    exact (verdict_law p q d ok t r (readY_law q d (proj1 ok) (proj2 (proj2 ok)) t v hy)).
Qed.

Theorem select1_law (m:N) (b:N.testbit m 0=true) : Use (Pick m) 1.
Proof.
  split.
  - unfold XWall. left. reflexivity.
  - unfold Pick. left. exact (conj b eq_refl).
Qed.

Theorem select2_law (m:N) (b:N.testbit m 1=true) : Use (Pick m) 3.
Proof.
  split.
  - unfold XWall. do 1 right. left. reflexivity.
  - unfold Pick. do 1 right. left. exact (conj b eq_refl).
Qed.

Theorem select3_law (m:N) (b:N.testbit m 2=true) : Use (Pick m) 5.
Proof.
  split.
  - unfold XWall. do 2 right. left. reflexivity.
  - unfold Pick. do 2 right. left. exact (conj b eq_refl).
Qed.

Theorem select4_law (m:N) (b:N.testbit m 3=true) : Use (Pick m) 7.
Proof.
  split.
  - unfold XWall. do 3 right. left. reflexivity.
  - unfold Pick. do 3 right. left. exact (conj b eq_refl).
Qed.

Theorem select5_law (m:N) (b:N.testbit m 4=true) : Use (Pick m) 9.
Proof.
  split.
  - unfold XWall. do 4 right. left. reflexivity.
  - unfold Pick. do 4 right. left. exact (conj b eq_refl).
Qed.

Theorem select6_law (m:N) (b:N.testbit m 5=true) : Use (Pick m) 11.
Proof.
  split.
  - unfold XWall. do 5 right. left. reflexivity.
  - unfold Pick. do 5 right. left. exact (conj b eq_refl).
Qed.

Theorem select7_law (m:N) (b:N.testbit m 6=true) : Use (Pick m) 13.
Proof.
  split.
  - unfold XWall. do 6 right. left. reflexivity.
  - unfold Pick. do 6 right. left. exact (conj b eq_refl).
Qed.

Theorem select8_law (m:N) (b:N.testbit m 7=true) : Use (Pick m) 15.
Proof.
  split.
  - unfold XWall. do 7 right. left. reflexivity.
  - unfold Pick. do 7 right. left. exact (conj b eq_refl).
Qed.

Theorem select9_law (m:N) (b:N.testbit m 8=true) : Use (Pick m) 17.
Proof.
  split.
  - unfold XWall. do 8 right. left. reflexivity.
  - unfold Pick. do 8 right. left. exact (conj b eq_refl).
Qed.

Theorem select10_law (m:N) (b:N.testbit m 9=true) : Use (Pick m) 19.
Proof.
  split.
  - unfold XWall. do 9 right. left. reflexivity.
  - unfold Pick. do 9 right. left. exact (conj b eq_refl).
Qed.

Theorem select11_law (m:N) (b:N.testbit m 10=true) : Use (Pick m) 21.
Proof.
  split.
  - unfold XWall. do 10 right. reflexivity.
  - unfold Pick. do 10 right. exact (conj b eq_refl).
Qed.
