From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes.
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



Definition Guide (x:Q) (w l u f:K) (j:Z) :=
  0<=l /\ u<=2000000000 /\ l<=20*cast j-10 /\ 20*cast j+10<=u /\
  l+2<=f /\ f+3<=u /\ 20*cast j-10<=f /\ f+1<=20*cast j+10 /\
  probe x base w f<0 /\ 0<probe x base w (f+1).
Definition Box (p d:Q) (w l u:K) := probe p d w l<=0 /\ 0<=probe p d w u.

Theorem clock_law (n:nat) (g:(8<=n)%nat) (a b f l u:K) (j:Z)
    (d:l<=20*cast j-10) (e:20*cast j+10<=u)
    (s:l+2<=f) (t:f+3<=u)
    (r:20*cast j-10<=f) (k:f+1<=20*cast j+10)
    (v:f<2000000000*a) (y:2000000000*a<f+1) (c:CoPrint n a b) :
    l<=2000000000*b /\ 2000000000*b<=u.
Proof.
  destruct (Nat.le_gt_cases 9 n) as [h|h].
  - destruct (close_law n h _ _ c) as [q z]. split;lra.
  - assert (n=8%nat) by lia. subst n.
    destruct c as [i [p q]].
    pose proof (proj2 (separate_law i (j-1)%Z _ _ p q)) as left.
    pose proof (proj1 (separate_law i j _ _ p q)) as right.
    rewrite !minus_IZR in left.
    specialize (left (ltac:(lra))). specialize (right (ltac:(lra))). split;lra.
Qed.

Theorem box_law (n:nat) (g:(8<=n)%nat) (x p d:Q) (rise:Rising x base)
    (leg:Legal d) (inc:Rising p d) (w l u f:K) (j:Z)
    (z:Guide x w l u f j) (c:Agrees n x p d w) : Box p d w l u.
Proof.
  destruct z as [A [B [C [D [E [F [G [H [I J]]]]]]]]].
  destruct c as [a [b [ha [[r [s y]] h]]]].
  destruct (bound_law x base base_law rise w (f/2000000000) ((f+1)/2000000000)
    a ha (ltac:(lra)) (ltac:(lra)) I (ltac:(lra)) J) as [q m].
  destruct (clock_law n g a b f l u j C D E F G H (ltac:(lra)) (ltac:(lra)) h) as [lo hi].
  split;unfold probe.
  - destruct (Req_dec (l/2000000000) b) as [k|k]. rewrite k,y. lra.
    pose proof (proj2 (travel_law _ _ leg inc w (l/2000000000) b (ltac:(lra)) (ltac:(lra)) s) y). lra.
  - destruct (Req_dec b (u/2000000000)) as [k|k]. rewrite <- k,y. lra.
    pose proof (proj1 (travel_law _ _ leg inc w b (u/2000000000) r (ltac:(lra)) (ltac:(lra))) y). lra.
Qed.

Theorem visit_law (p d:Q) (w l u:K) (z:0<=l) (o:l<u) (b:u<=1)
    (x:swing 10 p d w l<0) (y:0<swing 10 p d w u) :
    exists t:K, Hit p d w t /\ l<=t /\ t<=u.
Proof.
  destruct (IVT _ l u (continuous_law 10 p d w) o x y) as [t [[a c] k]].
  exists t. split. unfold Hit. repeat split;lra. tauto.
Qed.

Definition Nested (n:nat) (m:Z) :=
  exists j:Z, ((2*j-1)*10000000<=(2*m-1)*10^Z.of_nat n)%Z /\
              ((2*m+1)*10^Z.of_nat n<=(2*j+1)*10000000)%Z.

Theorem nesting_law (n:nat) (m:Z) (c:Nested n m) (a b:K)
    (l:2*cast m-1<=20000000*a) (u:20000000*a<=2*cast m+1)
    (g:2*cast m-1<=20000000*b) (h:20000000*b<=2*cast m+1) : CoPrint n a b.
Proof.
  destruct c as [j [r s]]. apply IZR_le in r,s.
  rewrite !mult_IZR,!minus_IZR,!mult_IZR,<-pow_IZR in r.
  rewrite !mult_IZR,!plus_IZR,!mult_IZR,<-pow_IZR in s.
  assert (p:0<=10^n) by (apply pow_le;lra).
  pose proof (Rmult_le_compat_r _ _ _ p l).
  pose proof (Rmult_le_compat_r _ _ _ p u).
  pose proof (Rmult_le_compat_r _ _ _ p g).
  pose proof (Rmult_le_compat_r _ _ _ p h).
  exists j. unfold Seen. repeat split;lra.
Qed.

Definition Brackets (x p:Q) (w:K) (m:Z) :=
  (1<=m)%Z /\ (m<=9999999)%Z /\
  swing 10 x base w ((2*cast m-1)/20000000)<0 /\
  0<swing 10 x base w ((2*cast m+1)/20000000) /\
  swing 10 p rivalD w ((2*cast m-1)/20000000)<0 /\
  0<swing 10 p rivalD w ((2*cast m+1)/20000000).

Theorem lower_law (n:nat) (m:Z) (x p:Q) (w:K)
    (c:Nested n m) (z:Brackets x p w m) : Agrees n x p rivalD w.
Proof.
  destruct z as [l [u [f [g [r s]]]]].
  apply IZR_le in l,u.
  set (i:=(2*cast m-1)/20000000). set (j:=(2*cast m+1)/20000000).
  assert (lo:0<=i) by (unfold i;lra). assert (o:i<j) by (unfold i,j;lra).
  assert (hi:j<=1) by (unfold j;lra).
  destruct (TimeBoxes.visit_law _ _ _ _ _ lo o hi f g) as [a [ha [al ah]]].
  destruct (TimeBoxes.visit_law _ _ _ _ _ lo o hi r s) as [b [hb [bl bh]]].
  exists a,b. split. exact ha. split. exact hb. apply (nesting_law n m c);unfold i,j in *;lra.
Qed.
