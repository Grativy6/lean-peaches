From Stdlib Require Import ZArith Reals Lra Lia.
From Stdlib Require Import List.
Require Import ClockAlgebra ClockRank Crossings OneDigit Reserve.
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

Definition Vec := nat->K.
Definition blend (x y:Vec) (a:K) : Vec := fun j=>x j+a*y j.
Definition mark (i:nat) (w:Vec) := w i.
Definition unitVec (i:nat) : Vec := fun j => if Nat.eq_dec i j then 1 else 0.
Definition ndax (w:Vec) := mkQ (w 0%nat) (w 1%nat) (w 2%nat).
Definition nday (w:Vec) := mkQ (w 3%nat) (w 4%nat) (w 5%nat).
Definition denv (w:Vec) := mkQ 0 (w 6%nat) (w 7%nat).
Definition cushion (w:Vec) := 1+Rabs (w 6%nat)+Rabs (w 7%nat).

Definition testX (t : K) (w : Vec) :=
  cross (ndax w) numX (denv w) t.

Definition testY (t : K) (w : Vec) :=
  cross (nday w) numY (denv w) t.

Definition vary (w : Vec) (p x : Q) :=
  mix (cushion w) (-1) p x.

Definition newX (w : Vec) :=
  vary w numX (ndax w).

Definition newY (w : Vec) :=
  vary w numY (nday w).

Definition newD (w : Vec) :=
  vary w base (denv w).

Theorem probes_law (t:K) : Linear Vec blend (testX t) /\ Linear Vec blend (testY t).
Proof.
  split;intros x y a;unfold testX,testY,ndax,nday,denv,blend,cross,ClockAlgebra.val;
    cbn [ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc ClockAlgebra.mkQ fst snd];ring.
Qed.

Theorem linear_law (w:Vec) (p x:Q) (t:K) :
    val (vary w p x) t=cushion w*val p t+val x t.
Proof. unfold vary. rewrite (mix_law R 0 1 Rplus Rmult Rminus Ropp RTheory). ring. Qed.

Theorem unchanged_law (w:Vec) (t:K) :
    cross (newX w) numX (newD w) t=testX t w /\
    cross (newY w) numY (newD w) t=testY t w.
Proof.
  unfold testX,testY,newX,newY,newD,cross. rewrite !linear_law. split;ring.
Qed.

Theorem positive_law (w:Vec) : Legal (newD w).
Proof.
  intros t a b. assert (gt:1<val base t).
  { unfold base,ClockAlgebra.val. cbn [ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc ClockAlgebra.mkQ fst snd]. nra. }
  pose proof (Rabs_pos (w 6%nat)). pose proof (Rabs_pos (w 7%nat)).
  assert (h:0<cushion w) by (unfold cushion;lra).
  assert (l:-Rabs (w 6%nat)<=w 6%nat*t).
  { pose proof (Rle_abs (-(w 6%nat))) as e. rewrite Rabs_Ropp in e. nra. }
  assert (g:-Rabs (w 7%nat)<=w 7%nat*t*t).
  { pose proof (Rle_abs (-(w 7%nat))) as e. rewrite Rabs_Ropp in e.
    assert (0<=t*t<=1) by nra. nra. }
  pose proof (Rmult_lt_compat_l _ _ _ h gt).
  unfold newD. rewrite linear_law. unfold denv.
  replace (val (mkQ 0 (w 6%nat) (w 7%nat)) t) with (0+w 6%nat*t+w 7%nat*t*t) by reflexivity.
  unfold cushion in *. lra.
Qed.

Theorem vanish_law (w:Vec) (id:Identical (newX w) (newY w) (newD w)) :
    forall i,(i<8)%nat -> w i=0.
Proof.
  assert (c:qa (newD w)=cushion w*qa base).
  { unfold newD,vary,denv,ClockAlgebra.mix. cbn [ClockAlgebra.mkQ ClockAlgebra.qa fst]. ring. }
  pose proof (constant_law _ base_law) as nn.
  assert (z:forall t:K,val (ndax w) t=0 /\ val (nday w) t=0 /\ val (denv w) t=0).
  { intro t. destruct (id t) as [h [g k]].
    rewrite c in h,g,k. unfold newX in h. unfold newY in g. unfold newD in k.
    rewrite linear_law in h,g,k. repeat split;nra. }
  pose proof (z 0) as a. pose proof (z 1) as b. pose proof (z (-1)) as d.
  clear z id. unfold ndax,nday,denv,ClockAlgebra.val in a,b,d.
  cbn [ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc ClockAlgebra.mkQ fst snd] in a,b,d.
  intros i hi. do 8 (destruct i as [|i];[lra|]). lia.
Qed.

Definition Gets (m n:nat) (x y:nat->K) :=
  forall p q d:Q,Legal d -> (forall i,(i<m)%nat -> cross p numX d (x i)=0) ->
    (forall i,(i<n)%nat -> cross q numY d (y i)=0) -> Identical p q d.

Theorem rigid_law (m n:nat) (x y:nat->K) (got:Gets m n x y) (w:Vec)
    (hx:forall i,(i<m)%nat -> testX (x i) w=0) (hy:forall i,(i<n)%nat -> testY (y i) w=0) :
    forall i,(i<8)%nat -> w i=0.
Proof.
  apply vanish_law. apply got. apply positive_law.
  - intros i h. rewrite (proj1 (unchanged_law w (x i))). exact (hx _ h).
  - intros i h. rewrite (proj2 (unchanged_law w (y i))). exact (hy _ h).
Qed.

Theorem total_law (m n:nat) (x y:nat->K) (got:Gets m n x y) :
    (8<=m+n)%nat.
Proof.
  set (tests:=List.app (map (fun i=>testX (x i)) (seq 0 m)) (map (fun i=>testY (y i)) (seq 0 n))).
  assert (valid:forall f,In f tests -> Linear Vec blend f).
  { intros f h. unfold tests in h. apply in_app_iff in h. destruct h as [h|h].
    - apply in_map_iff in h. destruct h as [j [<- _]]. exact (proj1 (probes_law _)).
    - apply in_map_iff in h. destruct h as [j [<- _]]. exact (proj2 (probes_law _)). }
  assert (dual:Dual Vec mark (seq 0 8) unitVec).
  { intros i _. unfold mark,unitVec. split.
    - destruct (Nat.eq_dec i i);congruence.
    - intros j _ h. destruct (Nat.eq_dec i j);congruence. }
  destruct (Nat.le_gt_cases 8 (m+n)) as [ok|h0]. exact ok.
  assert (short:(length tests < length (seq 0 8))%nat).
  { unfold tests. rewrite length_app,!length_map,!length_seq. exact h0. }
  destruct (free_law Vec blend mark (ltac:(intros j u v a;reflexivity)) _ (seq_NoDup 8 0)
    unitVec dual tests valid short) as [w [z [i [mem one]]]].
  assert (hx:forall j,(j<m)%nat -> testX (x j) w=0).
  { intros j hj. apply z. apply in_app_iff. left. apply in_map_iff. exists j. split. reflexivity. apply in_seq. lia. }
  assert (hy:forall j,(j<n)%nat -> testY (y j) w=0).
  { intros j hj. apply z. apply in_app_iff. right. apply in_map_iff. exists j. split. reflexivity. apply in_seq. lia. }
  apply in_seq in mem. pose proof (rigid_law _ _ _ _ got w hx hy i (ltac:(lia))) as c. unfold mark in one. lra.
Qed.

Definition hidden (u v:K) (i:nat) : Vec := fun j=>
  if Nat.eq_dec j i then u*v else if Nat.eq_dec j (i+1) then -(u+v) else if Nat.eq_dec j (i+2) then 1 else 0.

Theorem sides_law (m n:nat) (x y:nat->K) (got:Gets m n x y) : (3<=m)%nat /\ (3<=n)%nat.
Proof.
  split.
  - destruct (Nat.le_gt_cases 3 m);auto.
    set (w:=hidden (x 0%nat) (x 1%nat) 0%nat).
    assert (f:forall i,(i<m)%nat->testX (x i) w=0).
    { intros i hi. destruct i as [|[|i]];[| |lia];unfold testX,cross,w,ndax,denv,ClockAlgebra.val;cbn;ring. }
    assert (g:forall i,(i<n)%nat->testY (y i) w=0).
    { intros i _. unfold testY,cross,w,nday,denv,ClockAlgebra.val;cbn;ring. }
    pose proof (rigid_law m n x y got w f g 2%nat (ltac:(lia))) as v. change (1=0) in v. lra.
  - destruct (Nat.le_gt_cases 3 n);auto.
    set (w:=hidden (y 0%nat) (y 1%nat) 3%nat).
    assert (f:forall i,(i<m)%nat->testX (x i) w=0).
    { intros i _. unfold testX,cross,w,ndax,denv,ClockAlgebra.val;cbn;ring. }
    assert (g:forall i,(i<n)%nat->testY (y i) w=0).
    { intros i hi. destruct i as [|[|i]];[| |lia];unfold testY,cross,w,nday,denv,ClockAlgebra.val;cbn;ring. }
    pose proof (rigid_law m n x y got w f g 5%nat (ltac:(lia))) as v. change (1=0) in v. lra.
Qed.
