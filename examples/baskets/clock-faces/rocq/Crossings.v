From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank.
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

Definition wave (k : K) (p d : Q) (t : K) :=
  2*k*ratio p d t.

Definition swing (k : K) (p d : Q) (w t : K) :=
  2*k*val p t - w*val d t.

Definition Fast (p:Q) := forall a b:K,0<=a -> a<b -> b<=1 -> ratio p base a < ratio p base b.
Definition Seen (i:Z) (z:K) := 2*cast i-1<=z /\ z<=2*cast i+1.
Definition Shared (k:K) (p d ref:Q) := forall t:K,0<=t -> t<=1 ->
  exists i:Z, Seen i (wave k ref base t) /\ Seen i (wave k p d t).
Definition Visit (k:K) (ref:Q) (j:Z) (t:K) := 0<t /\ t<1 /\ wave k ref base t=2*cast j+1.

Theorem progress_law : Fast numX /\ Fast numY.
Proof.
  assert (pair:forall a b:K,0<=a->a<b->b<=1->
    ratio numX base a < ratio numX base b /\ ratio numY base a<ratio numY base b).
  { intros a b lo ab hi.
  pose proof (base_law a lo (ltac:(lra))) as ia.
  pose proof (base_law b (ltac:(lra)) hi) as ib.
  assert (p:0<=a*b) by nra.
  assert (dx:val numX b * val base a - val numX a * val base b =
      (b-a)*(1935867249439332575103360+1396028927281660825440*(b+a)+790347494397019608*b*a))
    by (unfold ClockAlgebra.val,numX,numY,base;cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];ring).
  assert (dy:val numY b * val base a - val numY a * val base b =
      (b-a)*(792678767355602496974976-271371001489631836128*(b+a)+718412002115353224*b*a))
    by (unfold ClockAlgebra.val,numX,numY,base;cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];ring).
  assert (x:val numX a*val base b < val numX b*val base a).
  { apply Rminus_gt. rewrite dx. apply Rmult_lt_0_compat;lra. }
  assert (y:val numY a*val base b < val numY b*val base a).
  { apply Rminus_gt. rewrite dy. apply Rmult_lt_0_compat;lra. }
  unfold ratio. split;apply (Rmult_lt_reg_r (val base a*val base b));try nra.
  - replace (val numX a/val base a*(val base a*val base b)) with (val numX a*val base b) by (field;lra).
    replace (val numX b/val base b*(val base a*val base b)) with (val numX b*val base a) by (field;lra). exact x.
  - replace (val numY a/val base a*(val base a*val base b)) with (val numY a*val base b) by (field;lra).
    replace (val numY b/val base b*(val base a*val base b)) with (val numY b*val base a) by (field;lra). exact y.
  }
  split;intros a b h u g;destruct (pair a b h u g);assumption.
Qed.

Theorem wave_law (k:K) (pos:0<k) (p:Q) (fast:Fast p) (a b:K)
    (lo:0<=a) (ab:a<b) (hi:b<=1) : wave k p base a < wave k p base b.
Proof. unfold wave. apply Rmult_lt_compat_l. lra. exact (fast _ _ lo ab hi). Qed.

Theorem continuous_law (k:K) (p d:Q) (w:K) : continuity (swing k p d w).
Proof. intro t. unfold swing,ClockAlgebra.val. reg. Qed.

Theorem sign_law (k:K) (p d:Q) (w t:K) (h:Legal d) (lo:0<=t) (hi:t<=1) :
    (swing k p d w t<0 <-> wave k p d t<w) /\
    (0<swing k p d w t <-> w<wave k p d t) /\
    (swing k p d w t=0 <-> wave k p d t=w).
Proof.
  pose proof (h t lo hi) as s.
  assert (z:swing k p d w t=(wave k p d t-w)*val d t) by (unfold swing,wave,ratio;field;lra).
  rewrite z. repeat split;intro;nra.
Qed.

Theorem visit_law (k:K) (p:Q) (j:Z)
    (l:wave k p base 0<2*cast j+1) (r:2*cast j+1<wave k p base 1) :
    exists t,Visit k p j t.
Proof.
  pose proof (proj2 (proj1 (sign_law k p base _ _ base_law (Rle_refl _) Rle_0_1)) l) as a.
  pose proof (proj2 (proj1 (proj2 (sign_law k p base _ _ base_law Rle_0_1 (Rle_refl _)))) r) as b.
  destruct (IVT _ 0 1 (continuous_law k p base (2*cast j+1)) Rlt_0_1 a b) as [t [[lo hi] eq0]].
  pose proof (proj1 (proj2 (proj2 (sign_law _ _ _ _ _ base_law lo hi))) eq0) as v.
  exists t. split. destruct (Req_dec t 0);[subst;lra|lra].
  split. destruct (Req_dec t 1);[subst;lra|lra]. exact v.
Qed.

Theorem separate_law (i j:Z) (x y:K) (hx:Seen i x) (hy:Seen i y) :
    (x<2*cast j+1 -> y<=2*cast j+1) /\ (2*cast j+1<x -> 2*cast j+1<=y).
Proof.
  destruct hx,hy. destruct (Z_le_dec i j) as [q|q].
  - pose proof (IZR_le _ _ q). split;intros;lra.
  - assert (w:(j+1<=i)%Z) by lia. apply IZR_le in w. rewrite plus_IZR in w. split;intros;lra.
Qed.

Theorem seam_law (g:K->K) (t:K) (ct:continuity g) (l:0<t) (r:t<1)
    (before:forall s,0<=s -> s<t -> g s<=0) (after:forall s,t<s -> s<=1 -> 0<=g s) :
    g t=0.
Proof.
  pose proof (before 0 (Rle_refl _) l) as a.
  pose proof (after 1 r (Rle_refl _)) as b.
  set (h:=fun a=>g a-g t/2).
  assert (cont:continuity h).
  { intro z. unfold h. apply continuity_pt_minus. apply ct. apply continuity_pt_const. red. reflexivity. }
  destruct (total_order_T (g t) 0) as [[p|p]|p].
  - destruct (IVT h t 1 cont r (ltac:(unfold h;lra)) (ltac:(unfold h;lra))) as [s [[lo hi] e]].
    unfold h in e. assert (t<s) by (destruct (Req_dec t s);[subst;lra|lra]).
    pose proof (after s H hi). lra.
  - exact p.
  - destruct (IVT h 0 t cont l (ltac:(unfold h;lra)) (ltac:(unfold h;lra))) as [s [[lo hi] e]].
    unfold h in e. assert (s<t) by (destruct (Req_dec t s);[subst;lra|lra]).
    pose proof (before s lo H). lra.
Qed.

Theorem forced_law (k:K) (pos:0<k) (p d ref:Q)
    (h:Legal d) (f:Fast ref) (agree:Shared k p d ref)
    (j:Z) (t:K) (ev:Visit k ref j t) : cross p ref d t=0.
Proof.
  destruct ev as [l [r atT]].
  assert (same:swing k p d (2*cast j+1) t=0).
  { apply (seam_law _ _ (continuous_law _ _ _ _) l r).
    - intros s hs st. destruct (agree s hs (ltac:(lra))) as [i [u v]].
      pose proof (wave_law k pos _ f s t hs st (Rlt_le _ _ r)) as e.
      rewrite atT in e. pose proof (proj1 (separate_law _ j _ _ u v) e) as a.
      pose proof (proj2 (sign_law k p d (2*cast j+1) s h hs (ltac:(lra)))) as z. lra.
    - intros s ts hs. destruct (agree s (ltac:(lra)) hs) as [i [u v]].
      pose proof (wave_law k pos _ f t s (Rlt_le _ _ l) ts hs) as e.
      rewrite atT in e. pose proof (proj2 (separate_law _ j _ _ u v) e) as a.
      pose proof (proj1 (sign_law k p d (2*cast j+1) s h (ltac:(lra)) hs)) as z. lra. }
  pose proof (proj1 (proj2 (proj2 (sign_law _ _ _ _ _ h (Rlt_le _ _ l) (Rlt_le _ _ r)))) same) as m.
  unfold wave,ratio in m,atT. unfold cross.
  assert (rel:val p t/val d t=val ref t/val base t).
  { apply Rmult_eq_reg_l with (r:=2*k);lra. }
  pose proof (h t (Rlt_le _ _ l) (Rlt_le _ _ r)).
  pose proof (base_law t (Rlt_le _ _ l) (Rlt_le _ _ r)).
  replace (val p t*val base t-val ref t*val d t) with ((val p t/val d t-val ref t/val base t)*(val d t*val base t)) by (field;lra).
  rewrite rel. ring.
Qed.

Theorem ordered_law (k:K) (pos:0<k) (ref:Q) (fast:Fast ref) (i j:Z)
    (ij:(i<j)%Z) (t u:K) (p:Visit k ref i t) (q:Visit k ref j u) : t<u.
Proof.
  destruct p as [l [r a]]. destruct q as [s [v b]].
  pose proof (IZR_lt _ _ ij).
  destruct (total_order_T t u) as [[h|h]|h].
  - exact h.
  - subst t. lra.
  - pose proof (wave_law k pos ref fast u t (Rlt_le _ _ s) h (Rlt_le _ _ r)). lra.
Qed.
