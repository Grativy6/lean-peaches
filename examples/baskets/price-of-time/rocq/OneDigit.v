From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings.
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



Definition Match (k:K) (p q d:Q) := Legal d /\ Shared k p d numX /\ Shared k q d numY.
Definition Recovers (k:K) := forall p q d:Q, Match k p q d ->
    forall t:K,0<=t -> t<=1 -> ratio p d t=ratio numX base t /\ ratio q d t=ratio numY base t.

Theorem five_law (m:Z) (h:(1<=m)%Z) (i:Z) (l:(0<=i)%Z) (r:(i<=4)%Z) :
    exists t, Visit (10*cast m) numX (8441*m+i)%Z t.
Proof.
  apply IZR_le in h,l,r. apply visit_law;unfold wave,ratio,numX,base,ClockAlgebra.val;
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];
    rewrite plus_IZR,mult_IZR;lra.
Qed.

Theorem three_law (m:Z) (h:(1<=m)%Z) (i:Z) (l:(0<=i)%Z) (r:(i<=2)%Z) :
    exists t, Visit (10*cast m) numY ((-866)*m+i)%Z t.
Proof.
  apply IZR_le in h,l,r. apply visit_law;unfold wave,ratio,numY,base,ClockAlgebra.val;
    cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd];
    rewrite plus_IZR,mult_IZR;lra.
Qed.

Theorem x_law (m:Z) (h:(1<=m)%Z) (p d:Q) (leg:Legal d) (same:Shared (10*cast m) p d numX) :
    Five (cross p numX d).
Proof.
  assert (k:0<10*cast m) by (apply IZR_le in h;lra).
  destruct (five_law m h 0%Z (ltac:(lia)) (ltac:(lia))) as [a h0].
  destruct (five_law m h 1%Z (ltac:(lia)) (ltac:(lia))) as [b h1].
  destruct (five_law m h 2%Z (ltac:(lia)) (ltac:(lia))) as [c h2].
  destruct (five_law m h 3%Z (ltac:(lia)) (ltac:(lia))) as [e h3].
  destruct (five_law m h 4%Z (ltac:(lia)) (ltac:(lia))) as [f h4].
  pose proof (ordered_law _ k _ (proj1 progress_law)) as ord.
  pose proof (forced_law _ k _ _ _ leg (proj1 progress_law) same) as hit.
  exists a,b,c,e,f.
  split. exact (ord (8441*m+0)%Z (8441*m+1)%Z (ltac:(lia)) _ _ h0 h1).
  split. exact (ord (8441*m+1)%Z (8441*m+2)%Z (ltac:(lia)) _ _ h1 h2).
  split. exact (ord (8441*m+2)%Z (8441*m+3)%Z (ltac:(lia)) _ _ h2 h3).
  split. exact (ord (8441*m+3)%Z (8441*m+4)%Z (ltac:(lia)) _ _ h3 h4).
  exact (conj (hit _ _ h0) (conj (hit _ _ h1) (conj (hit _ _ h2) (conj (hit _ _ h3) (hit _ _ h4))))).
Qed.

Definition ThreeOn (f:K->K) := exists a b c:K,a<b /\ b<c /\
  (val base a<>0 /\ f a=0) /\ (val base b<>0 /\ f b=0) /\ (val base c<>0 /\ f c=0).

Theorem y_law (m:Z) (h:(1<=m)%Z) (q d:Q) (leg:Legal d) (same:Shared (10*cast m) q d numY) :
    ThreeOn (cross q numY d).
Proof.
  assert (k:0<10*cast m) by (apply IZR_le in h;lra).
  destruct (three_law m h 0%Z (ltac:(lia)) (ltac:(lia))) as [a h0].
  destruct (three_law m h 1%Z (ltac:(lia)) (ltac:(lia))) as [b h1].
  destruct (three_law m h 2%Z (ltac:(lia)) (ltac:(lia))) as [c h2].
  pose proof (ordered_law _ k _ (proj2 progress_law)) as ord.
  pose proof (forced_law _ k _ _ _ leg (proj2 progress_law) same) as hit.
  exists a,b,c.
  split. exact (ord ((-866)*m+0)%Z ((-866)*m+1)%Z (ltac:(lia)) _ _ h0 h1).
  split. exact (ord ((-866)*m+1)%Z ((-866)*m+2)%Z (ltac:(lia)) _ _ h1 h2).
  assert (aux:forall j t,Visit (10*cast m) numY j t -> val base t<>0 /\ cross q numY d t=0).
  { intros j t v. split. destruct v as [lo [hi e]]. pose proof (base_law t (ltac:(lra)) (ltac:(lra))). lra.
    exact (hit j t v). }
  exact (conj (aux _ _ h0) (conj (aux _ _ h1) (aux _ _ h2))).
Qed.

Theorem eight_law (p q d:Q) (hx:Five (cross p numX d)) (hy:ThreeOn (cross q numY d)) :
    Identical p q d.
Proof.
  pose proof (proj2 (joint_law _ _ hx)) as den.
  assert (lower:forall t:K,val base t<>0 /\ cross q numY d t=0 -> qa base*val q t-qa d*val numY t=0).
  { intros t [z k]. unfold cross in k.
    apply Rmult_eq_reg_l with (r:=val base t);[|exact z].
    replace (val base t*(qa base*val q t-qa d*val numY t)) with
      (qa base*(val q t*val base t-val numY t*val d t)+val numY t*(qa base*val d t-qa d*val base t)) by ring.
    rewrite k,(den t). ring. }
  destruct hy as [a [b [c [u [v [g1 [g2 g3]]]]]]].
  apply recover_law. exact hx. exists a,b,c. exact (conj u (conj v (conj (lower _ g1) (conj (lower _ g2) (lower _ g3))))).
Qed.

Theorem clock_law (m:Z) (h:(1<=m)%Z) (p q d:Q) (ok:Match (10*cast m) p q d) : Identical p q d.
Proof.
  destruct ok as [a [b c]]. exact (eight_law _ _ _ (x_law m h p d a b) (y_law m h q d a c)).
Qed.

Theorem sufficient_law (n:nat) : Recovers (10^(n+1)).
Proof.
  assert (h:(1<=10^Z.of_nat n)%Z) by (pose proof (Z.pow_pos_nonneg 10 (Z.of_nat n) (ltac:(lia)) (ltac:(lia)));lia).
  intros p q d ok.
  replace (10^(n+1)) with (10*cast (10^Z.of_nat n)) in ok by (rewrite <-pow_IZR,pow_add;change (IZR 10) with 10;ring).
  exact (motion_law _ _ _ (proj1 ok) (clock_law _ h _ _ _ ok)).
Qed.
