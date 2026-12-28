From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings OneDigit.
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

Definition otherDen : Q :=
  mkQ 4 0 4.

Definition alternative (w a : K) :=
  mkQ (2*w-a) 1 (2*w).

Definition A (b : K) :=
  4*(b*b+1).

Definition B (a b : K) :=
  -8*(a*b+1).

Definition C (a : K) :=
  4*(a*a+1).

Definition D (a b : K) :=
  a-b.

Definition E (a b : K) :=
  b-a.

Definition oval (a b x y : K) :=
  A b*x*x+B a b*x*y+C a*y*y+D a b*x+E a b*y.

Definition disc (a b : K) :=
  B a b*B a b-4*A b*C a.

Definition det (a b : K) :=
  B a b*D a b*E a b-A b*E a b*E a b-C a*D a b*D a b.

Definition ExactReports (k:K) (p d ref:Q) :=
  forall t:K,0<=t -> t<=1 -> forall i:Z, Seen i (wave k ref base t) <-> Seen i (wave k p d t).
Definition Rising (p d:Q) :=
  forall a b:K,0<=a -> a<b -> b<=1 -> ratio p d a<ratio p d b.

Theorem legal_law : Legal otherDen.
Proof.
  intros t h j. unfold ClockAlgebra.val,otherDen.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. nra.
Qed.

Theorem position_law (w a t:K) :
    ratio (alternative w a) otherDen t=w/2+(t-a)/(4*(1+t*t)).
Proof.
  assert (0<1+t*t) by nra.
  unfold ratio,alternative,otherDen,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. field;nra.
Qed.

Theorem rising_law (w t:K) (lo:0<t) : Rising (alternative w t) otherDen.
Proof.
  intros a b ha ab hb.
  assert (p:0<4*(1+a*a)) by nra.
  assert (q:0<4*(1+b*b)) by nra.
  rewrite !position_law. apply Rplus_lt_compat_l.
  assert (z:0<1-a*b+t*(a+b)) by nra.
  assert (j:0<(b-a)*(1-a*b+t*(a+b))) by (apply Rmult_lt_0_compat;lra).
  apply (Rmult_lt_reg_r (4*(1+a*a)*(4*(1+b*b)))).
  - apply Rmult_lt_0_compat;assumption.
  - replace ((a-t)/(4*(1+a*a))*(4*(1+a*a)*(4*(1+b*b)))) with ((a-t)*(4*(1+b*b))) by (field;nra).
    replace ((b-t)/(4*(1+b*b))*(4*(1+a*a)*(4*(1+b*b)))) with ((b-t)*(4*(1+a*a))) by (field;nra).
    lra.
Qed.

Theorem ellipse_law (a b t:K) :
    oval a b (ratio (alternative 1689 a) otherDen t-1689/2)
      (ratio (alternative (-173) b) otherDen t-(-173)/2)=0.
Proof.
  assert (0<1+t*t) by nra. rewrite !position_law. unfold oval,A,B,C,D,E. field;nra.
Qed.

Theorem type_law (a b:K) (h:b<a) : disc a b<0 /\ det a b<>0.
Proof.
  assert (d:disc a b= -64*(a-b)^2) by (unfold disc,A,B,C;ring).
  assert (f:det a b= -4*(a-b)^4) by (unfold det,A,B,C,D,E;ring).
  rewrite d,f.
  assert (0<(a-b)^2) by (apply pow_lt;lra).
  assert (0<(a-b)^4) by (apply pow_lt;lra). split;lra.
Qed.

Theorem step_law (w a t:K) (ua:0<a) (av:a<1) (ht:0<=t) (hi:t<=1) :
    w-2<wave 1 (alternative w a) otherDen t /\ wave 1 (alternative w a) otherDen t<w+2 /\
    (wave 1 (alternative w a) otherDen t<=w <-> t<=a) /\
    (w<=wave 1 (alternative w a) otherDen t <-> a<=t).
Proof.
  assert (p:0<4*(1+t*t)) by nra.
  set (z:=(t-a)/(4*(1+t*t))).
  assert (e:z*(4*(1+t*t))=t-a) by (unfold z;field;nra).
  assert (l: -1<z) by (apply (Rmult_lt_reg_r _ _ _ p);nra).
  assert (r:z<1) by (apply (Rmult_lt_reg_r _ _ _ p);nra).
  unfold wave. rewrite position_law. fold z. repeat split;intros;nra.
Qed.

Theorem labels_law (j:Z) (x:K) (l:2*cast j+1-2<x) (r:x<2*cast j+1+2) (i:Z) :
    Seen i x <-> (i=j /\ x<=2*cast j+1) \/ (i=(j+1)%Z /\ 2*cast j+1<=x).
Proof.
  unfold Seen. split.
  - intros [a b].
    assert (u:(j-1<i)%Z) by (apply lt_IZR;rewrite minus_IZR;lra).
    assert (v:(i<j+2)%Z) by (apply lt_IZR;rewrite plus_IZR;lra).
    assert (cases:i=j \/ i=(j+1)%Z) by lia.
    destruct cases as [-> | ->].
    + left. auto.
    + right. rewrite plus_IZR in a. split;[reflexivity|lra].
  - intros [[-> e]|[-> e]]. split;lra. rewrite plus_IZR. split;lra.
Qed.

Theorem integer_law (j:Z) (ref:Q) (fast:Fast ref) (a:K) (ev:Visit 1 ref j a)
    (zero:2*cast j+1-2 < wave 1 ref base 0)
    (last:wave 1 ref base 1<2*cast j+1+2) :
    ExactReports 1 (alternative (2*cast j+1) a) otherDen ref /\
    Shared 1 (alternative (2*cast j+1) a) otherDen ref.
Proof.
  destruct ev as [ua [av k]].
  set (w:=2*cast j+1) in *.
  assert (bounds:forall t:K,0<=t -> t<=1 -> w-2<wave 1 ref base t /\ wave 1 ref base t<w+2).
  { intros t l r. split.
    - destruct (Req_dec t 0). subst. exact zero.
      pose proof (wave_law 1 Rlt_0_1 _ fast 0 t (Rle_refl _) (ltac:(lra)) r). lra.
    - destruct (Req_dec t 1). subst. exact last.
      pose proof (wave_law 1 Rlt_0_1 _ fast t 1 l (ltac:(lra)) (Rle_refl _)). lra. }
  assert (proof:ExactReports 1 (alternative w a) otherDen ref).
  { intros t l r i. destruct (bounds t l r) as [x0 x1].
    destruct (step_law w a t ua av l r) as [v0 [v1 [u b]]].
    rewrite (labels_law j _ x0 x1 i),(labels_law j _ v0 v1 i). fold w.
    rewrite u,b.
    assert (left:wave 1 ref base t<=w <-> t<=a).
    { destruct (total_order_T t a) as [[lt|eq]|gt].
      - pose proof (wave_law 1 Rlt_0_1 _ fast _ _ l lt (Rlt_le _ _ av)). split;lra.
      - subst. split;lra.
      - pose proof (wave_law 1 Rlt_0_1 _ fast _ _ (Rlt_le _ _ ua) gt r). split;lra. }
    assert (right:w<=wave 1 ref base t <-> a<=t).
    { destruct (total_order_T t a) as [[lt|eq]|gt].
      - pose proof (wave_law 1 Rlt_0_1 _ fast _ _ l lt (Rlt_le _ _ av)). split;lra.
      - subst. split;lra.
      - pose proof (wave_law 1 Rlt_0_1 _ fast _ _ (Rlt_le _ _ ua) gt r). split;lra. }
    rewrite left,right. reflexivity. }
  split. exact proof. intros t l r.
  destruct (bounds t l r) as [x0 x1].
  destruct (Rle_dec (wave 1 ref base t) w).
  - exists j. rewrite <-(proof t l r j). split;apply (labels_law j _ x0 x1 j);left;auto.
  - exists (j+1)%Z. rewrite <-(proof t l r (j+1)%Z). split;apply (labels_law j _ x0 x1 (j+1)%Z);right;split;[reflexivity|fold w;lra|reflexivity|fold w;lra].
Qed.

Theorem witness_law :
    exists a b:K, 0<b /\ b<a /\ a<1 /\
      Match 1 (alternative 1689 a) (alternative (-173) b) otherDen /\
      ExactReports 1 (alternative 1689 a) otherDen numX /\
      ExactReports 1 (alternative (-173) b) otherDen numY /\
      Rising (alternative 1689 a) otherDen /\ Rising (alternative (-173) b) otherDen /\
      disc a b < 0 /\ det a b <> 0 /\
      ratio (alternative 1689 a) otherDen 0 <> ratio numX base 0.
Proof.
  assert (x0:1687<wave 1 numX base 0<1689).
  { unfold wave,ratio,ClockAlgebra.val,numX,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  assert (x1:1689<wave 1 numX base 1<1691).
  { unfold wave,ratio,ClockAlgebra.val,numX,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  assert (y0: -175<wave 1 numY base 0< -173).
  { unfold wave,ratio,ClockAlgebra.val,numY,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  assert (y1: -173<wave 1 numY base 1< -171).
  { unfold wave,ratio,ClockAlgebra.val,numY,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  assert (hx:2*cast 844+1=1689) by lra.
  assert (hy:2*cast (-87)+1= -173) by lra.
  destruct (visit_law 1 numX 844%Z (ltac:(lra)) (ltac:(lra))) as [a ax].
  destruct (visit_law 1 numY (-87)%Z (ltac:(lra)) (ltac:(lra))) as [b by0].
  destruct (integer_law _ _ (proj1 progress_law) a ax (ltac:(lra)) (ltac:(lra))) as [px mx].
  destruct (integer_law _ _ (proj2 progress_law) b by0 (ltac:(lra)) (ltac:(lra))) as [py my0].
  rewrite hx in px,mx. rewrite hy in py,my0.
  destruct ax as [a0 [a1 ea]]. destruct by0 as [b0 [b1 eb]].
  assert (cut:wave 1 numX base (1/3)<1689 /\ -173<wave 1 numY base (1/3)).
  { unfold wave,ratio,ClockAlgebra.val,numX,numY,base. cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. split;lra. }
  assert (i:1/3<a).
  { destruct (Rlt_dec (1/3) a);auto. destruct (Req_dec a (1/3)). subst;lra.
    pose proof (wave_law 1 Rlt_0_1 _ (proj1 progress_law) a (1/3) (ltac:(lra)) (ltac:(lra)) (ltac:(lra))). lra. }
  assert (j:b<1/3).
  { destruct (Rlt_dec b (1/3));auto. destruct (Req_dec b (1/3)). subst;lra.
    pose proof (wave_law 1 Rlt_0_1 _ (proj2 progress_law) (1/3) b (ltac:(lra)) (ltac:(lra)) (ltac:(lra))). lra. }
  destruct (type_law a b (ltac:(lra))) as [f g].
  exists a,b. split. exact b0. split. lra. split. exact a1.
  split. exact (conj legal_law (conj mx my0)).
  split. exact px. split. exact py.
  split. apply rising_law. exact a0.
  split. apply rising_law. exact b0.
  split. exact f. split. exact g.
  rewrite position_law. unfold ratio,ClockAlgebra.val,numX,base.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. lra.
Qed.

Theorem exact_law (n:nat) : Recovers (10^n) <-> (1<=n)%nat.
Proof.
  destruct n as [|n].
  - change (Recovers 1 <-> (1<=0)%nat). split.
    + intro h.
      destruct witness_law as [a [b [_ [_ [_ [m [_ [_ [_ [_ [_ [_ neq]]]]]]]]]]]].
      exfalso. exact (neq (proj1 (h _ _ _ m 0 (Rle_refl _) Rle_0_1))).
    + lia.
  - split. lia. intro. replace (Datatypes.S n) with (n+1)%nat by lia. apply sufficient_law.
Qed.

Theorem parent_law (t:K) (lo:0<=t) (hi:t<=1) :
    let x:=ratio numX base t in
    let y:=ratio numY base t in
    290*x*x-1623*x*y-245*y*y-198825*x+274110*y-131857839=0.
Proof.
  pose proof (base_law t lo hi).
  intros x y. unfold x,y,ratio.
  set (u:=val numX t). set (v:=val numY t). set (d:=val base t) in *.
  replace (290*(u/d)*(u/d)-1623*(u/d)*(v/d)-245*(v/d)*(v/d)-198825*(u/d)+274110*(v/d)-131857839)
    with (((290*u-1623*v-198825*d)*u+(-245*v+274110*d)*v-131857839*d*d)/(d*d)) by (field;lra).
  assert (z:(290*u-1623*v-198825*d)*u+(-245*v+274110*d)*v-131857839*d*d=0).
  { unfold u,v,d,ClockAlgebra.val,numX,numY,base.
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd]. ring. }
  rewrite z. field;lra.
Qed.
