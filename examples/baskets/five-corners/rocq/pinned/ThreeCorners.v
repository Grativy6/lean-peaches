From Stdlib Require Import Arith Bool ZArith Lia List.
Import ListNotations.
Require Import SunflowerGaps OneBend BentTrial GentleTurn Clearance.

Definition AtOffset (d:nat) (p z:Spot) (o:Z) :=
  (2*(xx z-Z.of_nat d*xx p) = o /\ 2*(yy z-Z.of_nat d*yy p) = o)%Z.
Definition Holds (d e:nat) (p q r:Spot) (u v:Z) :=
  0<d /\ 899*d=1396*e /\ Proper u v /\
  InCell d e west p /\ InCell d e northQ q /\ InCell d e east r /\
  Dot u v p = Dot u v q /\ Dot u v p = Dot u v r.

Lemma tight (u v h t:Z)
  (w:yes (LineMask u v h t west)) (n:yes (LineMask u v h t northQ))
  (r:yes (LineMask u v h t east)) (eq:(899*Norm u v=1396*t)%Z) :
  (1133*u=263*v)%Z.
Proof.
  pose proof (bound_proj _ _ _ _ _ w) as a.
  pose proof (bound_proj _ _ _ _ _ n) as b.
  pose proof (bound_proj _ _ _ _ _ r) as c.
  unfold xx,yy,west,northQ,east in a,b,c. cbn [fst snd] in a,b,c.
  unfold Norm,addZ,mag in eq. lia.
Qed.

Theorem slope (d e:nat) (p q r:Spot) (u v:Z) (h:Holds d e p q r u v) :
    (1133*u=263*v)%Z.
Proof.
  destruct h as [pos [eq [_ [hp [hq [hr [pq pr]]]]]]].
  pose proof (projection_law d e p west p u v hp eq_refl) as m.
  pose proof (projection_law d e p northQ q u v hq (eq_sym pq)) as n.
  pose proof (projection_law d e p east r u v hr (eq_sym pr)) as k.
  assert (a:(899*Z.of_nat d=1396*Z.of_nat e)%Z) by lia.
  assert (h1:(899*Norm (mulZ (castZ d) u) (mulZ (castZ d) v) =
      1396*mulZ (castZ e) (Norm u v))%Z).
  { rewrite norm_scale. unfold mulZ,castZ.
    rewrite (Z.mul_assoc 899 _ _), (Z.mul_assoc 1396 _ _),a. reflexivity. }
  pose proof (tight _ _ _ _ m n k h1) as z.
  unfold mulZ,castZ in z. apply (Z.mul_reg_l _ _ (Z.of_nat d)); lia.
Qed.

Lemma equal_read (p q:Spot) (u v:Z) (g:Proper u v)
    (s:(1133*u=263*v)%Z) (h:Dot u v p=Dot u v q) :
    (263*xx p+1133*yy p = 263*xx q+1133*yy q)%Z.
Proof.
  assert (nz : u<>0%Z).
  { intro zero. assert (vv:v=0%Z) by lia. apply g. now rewrite zero,vv. }
  unfold Dot,addZ,mulZ in h.
  apply (Z.mul_reg_l _ _ u); try exact nz.
  pose proof (f_equal (fun k => (k*yy p)%Z) s) as a.
  pose proof (f_equal (fun k => (k*yy q)%Z) s) as b.
  cbn beta in a,b. nia.
Qed.

Lemma box (d e:nat) (p z:Spot) (h:InCell d e p z) :
  (-Z.of_nat e <= 2*(xx z-Z.of_nat d*xx p) <= Z.of_nat e /\
   -Z.of_nat e <= 2*(yy z-Z.of_nat d*yy p) <= Z.of_nat e)%Z.
Proof.
  destruct h as [x y]. unfold leZ,mag,double,subZ,mulZ,castZ in x,y.
  apply Z.abs_le in x,y. lia.
Qed.

Theorem corners (d e:nat) (p q r:Spot) (u v:Z) (h:Holds d e p q r u v) :
  AtOffset d west p (Z.of_nat e) /\ AtOffset d northQ q (-Z.of_nat e)%Z /\ AtOffset d east r (Z.of_nat e).
Proof.
  pose proof (slope _ _ _ _ _ _ _ h) as a.
  destruct h as [_ [price [proper [hp [hq [hr [pq pr]]]]]]].
  pose proof (equal_read _ _ _ _ proper a pq) as s.
  pose proof (equal_read _ _ _ _ proper a pr) as t.
  pose proof (box _ _ _ _ hp) as bp.
  pose proof (box _ _ _ _ hq) as bq.
  pose proof (box _ _ _ _ hr) as br.
  unfold AtOffset. unfold xx,yy,west,east,northQ in bp,bq,br,s,t |- *.
  cbn [fst snd] in bp,bq,br,s,t |- *. lia.
Qed.

Theorem witness :
  Holds 2792 1798 ((-1423021)%Z,637475%Z) (364853%Z,222461%Z) (1740315%Z,(-96821)%Z) 263%Z 1133%Z.
Proof.
  unfold Holds. split. lia. split. lia. unfold Proper,deny,eqZ.
  split. discriminate. repeat split; vm_compute; discriminate.
Qed.
