From Stdlib Require Import ZArith Reals Lra Lia.
Require Import TenGuard TenReports BorrowedDigit RealTen ClockData ClockSigns.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation inject := IZR.
Local Abbreviation Boxed := (inside R Rle IZR).
Local Abbreviation Locus := (Certified R 0 Rplus Rmult Rminus Rlt).



Definition Live (i : Zed) (h : K) (c : XY Zed) :=
  0 < value (curve coordD i) h /\
  ReportsAt coordX i (zx c) h /\ ReportsAt coordY i (zy c) h.

Definition Possible (d : K) (i : Zed) (c : XY Zed) :=
  exists h : K, -d<=h /\ h<=d /\ 0<=inject (nominal i)+h /\ inject (nominal i)+h<=inject unitTime /\ Live i h c.

Definition PointAt (d : K) (i : Zed) (p : XY K) :=
  exists c : XY Zed, Possible d i c /\ Boxed (tenBox c) p.

Definition Safe (d : K) :=
  forall p q r s t : XY K,
    PointAt d 58%Z p -> PointAt d 1724%Z q -> PointAt d 5234%Z r ->
    PointAt d 8281%Z s -> PointAt d 9942%Z t -> Locus p q r s t.

Theorem both_law (i : Zed) (p : XY Zed) (h : K)
    (hd : 0 < value (curve coordD i) h)
    (a : 0 < value (lowGap coordX i (zx p)) h) (b : 0 < value (highGap coordX i (zx p)) h)
    (c : 0 < value (lowGap coordY i (zy p)) h) (d : 0 < value (highGap coordY i (zy p)) h)
    (q : XY Zed) : Live i h q <-> q=p.
Proof.
  pose proof (ClockSigns.unique_law _ _ _ (zx q) _ hd a b) as xeq.
  pose proof (ClockSigns.unique_law _ _ _ (zy q) _ hd c d) as yeq.
  split.
  - intros [_ [s t]]. apply xeq in s. apply yeq in t.
    destruct q,p. unfold zx,zy in s,t. cbn [fst snd] in *. subst. reflexivity.
  - intros <-. exact (conj hd (conj (proj2 xeq eq_refl) (proj2 yeq eq_refl))).
Qed.

Theorem first_four_law (i : Zed) (p q : XY Zed) (h : K) (cert : steady i p)
    (lo : -inject windowSize <= h) (hi : h <= inject windowSize) : Live i h q <-> q=p.
Proof.
  destruct cert as [a [b [c [d e]]]].
  exact (both_law _ _ _ (interval_law _ _ a lo hi) (interval_law _ _ b lo hi)
    (interval_law _ _ c lo hi) (interval_law _ _ d lo hi) (interval_law _ _ e lo hi) _).
Qed.

Theorem last_law (q : XY Zed) (d h : K) (ok : 0<budget d)
    (lo : -d<=h) (hi : h<=d) : Live 9942%Z h q <-> q=readt.
Proof.
  pose proof (small_law d ok).
  assert (a:-inject windowSize<=h) by lra.
  assert (b:h<=inject windowSize) by lra.
  destruct ClockData.last_law as [a1 [a2 [a3 [a4 _]]]].
  exact (both_law _ readt _ (interval_law _ _ a1 a b) (interval_law _ _ a2 a b)
    (interval_law _ _ a3 a b) (worst_law d h ok lo hi) (interval_law _ _ a4 a b) _).
Qed.

Theorem adjacent_law (d:K) (hd:0<=d) (bad:budget d<=0) : Possible d 9942%Z adjacent.
Proof.
  destruct (cut_law d hd bad) as [v [a [b [c e]]]].
  assert (lo: -inject windowSize <= -v) by lra.
  assert (hi: -v <= inject windowSize) by lra.
  assert (nt:inject windowSize<inject (nominal 9942%Z)) by (apply IZR_lt;reflexivity).
  assert (mt:inject (nominal 9942%Z)<inject unitTime) by (apply IZR_lt;reflexivity).
  exists (-v). split;[lra|]. split;[lra|]. split;[lra|]. split;[lra|].
  destruct ClockData.last_law as [a1 [a2 [a3 [_ a5]]]].
  pose proof (interval_law _ _ a2 lo hi) as f.
  pose proof (interval_law _ _ a3 lo hi) as g.
  pose proof (interval_law _ _ a5 lo hi) as j.
  pose proof (offset_law coordY 9942%Z (zy readt) (zy readt-1)%Z (-v)) as eq0.
  replace (2*(zy readt-1+1-zy readt))%Z with 0%Z in eq0 by ring.
  change (value critical (-v) + value (highGap coordY 9942%Z (zy readt-1)%Z) (-v) =
    0*value (curve coordD 9942%Z) (-v)) in eq0.
  rewrite boundary_law in eq0.
  split. exact (interval_law _ _ a1 lo hi). split.
  - exact (conj (Rlt_le _ _ f) (Rlt_le _ _ g)).
  - split. exact (Rlt_le _ _ j).
    change (0<=value (highGap coordY 9942%Z (zy readt-1)%Z) (-v)). lra.
Qed.

Theorem safe_law (d:K) (ok:0<budget d) : Safe d.
Proof.
  pose proof (small_law d ok).
  assert (pinned:forall (i:Zed) (u:XY Zed) (z:XY K), steady i u -> PointAt d i z -> Boxed (tenBox u) z).
  { intros i u z cert [c [[h [l [r [_ [_ e]]]]] b]].
    pose proof (proj1 (first_four_law i u c h cert (ltac:(lra)) (ltac:(lra))) e) as t.
    subst. exact b. }
  intros p q r s t hp hq hr hs ht.
  destruct ht as [v [[h [l [m [_ [_ e]]]]] b]].
  pose proof (proj1 (last_law _ d h ok l m) e) as eqv. subst v.
  destruct four_law as [a1 [a2 [a3 a4]]].
  apply ten_real. apply ten_boxes_law.
  exact (conj (pinned _ _ _ a1 hp) (conj (pinned _ _ _ a2 hq)
    (conj (pinned _ _ _ a3 hr) (conj (pinned _ _ _ a4 hs) b)))).
Qed.

Theorem zero_law (d : K) (hd:0<=d) (i : Zed) (p : XY Zed)
    (a:(0<nominal i)%Z) (b:(nominal i<unitTime)%Z) (cert:steady i p) : Possible d i p.
Proof.
  pose proof (cast_positive _ a).
  pose proof (IZR_lt _ _ b).
  pose proof (cast_positive windowSize (ltac:(reflexivity))).
  exists 0. split;[lra|]. split;[lra|]. split;[lra|]. split;[lra|].
  exact (proj2 (first_four_law i p p 0 cert (ltac:(lra)) (ltac:(lra))) eq_refl).
Qed.

Definition mapped (p : XY Zed) : XY K := (inject (zx p),inject (zy p)).

Theorem map_cut_law (p q r s t:XY Zed) :
    inject (cut p q r s t) =
    deltaQ R Rplus Rmult Rminus
      (lead R Rmult Rminus (mapped p) (mapped q) (mapped r) (mapped s) (mapped t))
      (mix R Rmult Rminus (mapped p) (mapped q) (mapped r) (mapped s) (mapped t))
      (tailQ R Rmult Rminus (mapped p) (mapped q) (mapped r) (mapped s) (mapped t)).
Proof.
  unfold cut, deltaQ, mix, along, lead, tailQ, firstW, secondW, turn, dk, dx, dy,
    x, y, mapped, zx, zy. cbn [fst snd].
  repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR]. reflexivity.
Qed.

Theorem shared_law (d:K) (i:Zed) (p q:XY Zed) (time:Possible d i p) (inside0:insideI p q) :
    PointAt d i (mapped q).
Proof.
  assert (step:forall c z:Z, strictI (absI (z-stepI*c)%Z) span ->
    inBand R Rle IZR (tenBand c) (inject z)).
  { intros c z h. unfold strictI,absI in h. unfold inBand,tenBand,lo,hi,iv. cbn [fst snd].
    split;apply IZR_le;lia. }
  exists p. exact (conj time (conj (step _ _ (proj1 inside0)) (step _ _ (proj2 inside0)))).
Qed.

Theorem failure_law (d:K) (hd:0<=d) (bad:budget d<=0) : ~Safe d /\ cleanSet /\ tiltedSet.
Proof.
  destruct four_law as [c1 [c2 [c3 c4]]].
  pose proof (zero_law d hd 58%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c1) as p.
  pose proof (zero_law d hd 1724%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c2) as q.
  pose proof (zero_law d hd 5234%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c3) as r.
  pose proof (zero_law d hd 8281%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c4) as s.
  pose proof (adjacent_law d hd bad) as t.
  split;[|exact (conj hyperbola_law ellipse_law)].
  intro all. destruct ellipse_law as [[i1 [i2 [i3 [i4 i5]]]] [_ cutNeg]].
  pose proof (proj1 (proj2 (proj2 (all _ _ _ _ _
    (shared_law _ _ _ _ p i1) (shared_law _ _ _ _ q i2)
    (shared_law _ _ _ _ r i3) (shared_law _ _ _ _ s i4) (shared_law _ _ _ _ t i5))))) as g.
  rewrite <- map_cut_law in g. exact (Rlt_asym _ _ g (IZR_lt _ _ cutNeg)).
Qed.

Theorem exact_law (d:K) (hd:0<=d) : Safe d <-> 0 < budget d.
Proof.
  split.
  - intros ok. destruct (Rlt_dec 0 (budget d));auto.
    exfalso. exact (proj1 (failure_law _ hd (ltac:(lra))) ok).
  - exact (safe_law _).
Qed.

Theorem nonempty_law (d:K) (hd:0<=d) :
    PointAt d 58%Z (mapped (mid readp)) /\ PointAt d 1724%Z (mapped (mid readq)) /\
    PointAt d 5234%Z (mapped (mid readr)) /\ PointAt d 8281%Z (mapped (mid reads)) /\
    PointAt d 9942%Z (mapped (mid readt)).
Proof.
  destruct four_law as [c1 [c2 [c3 c4]]].
  assert (b:0<budget 0).
  { pose proof (cast_positive offset (ltac:(reflexivity))). unfold budget. lra. }
  assert (last:Possible d 9942%Z readt).
  { assert (a:0<inject (nominal 9942%Z)) by (apply IZR_lt;reflexivity).
    assert (z:inject (nominal 9942%Z)<inject unitTime) by (apply IZR_lt;reflexivity).
    exists 0. split;[lra|]. split;[lra|]. split;[lra|]. split;[lra|].
    exact (proj2 (last_law readt 0 0 b (ltac:(lra)) (ltac:(lra))) eq_refl). }
  assert (center:forall p:XY Zed,insideI p (mid p)).
  { intros [x y]. unfold insideI,mid,zx,zy,intPair. cbn [fst snd].
    rewrite !Z.sub_diag. split;reflexivity. }
  split. apply (shared_law _ _ readp _ (zero_law d hd 58%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c1) (center _)).
  split. apply (shared_law _ _ readq _ (zero_law d hd 1724%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c2) (center _)).
  split. apply (shared_law _ _ readr _ (zero_law d hd 5234%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c3) (center _)).
  split. apply (shared_law _ _ reads _ (zero_law d hd 8281%Z _ (ltac:(reflexivity)) (ltac:(reflexivity)) c4) (center _)).
  exact (shared_law _ _ _ _ last (center _)).
Qed.
