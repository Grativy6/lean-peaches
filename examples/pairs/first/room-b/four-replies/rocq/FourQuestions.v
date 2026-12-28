From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition Scalar := R.
Definition ErrorFn := R -> R -> R -> R.
Definition allR (f : R -> Prop) := forall x, f x.
Definition allE (f : ErrorFn -> Prop) := forall e, f e.
Definition someE (f : ErrorFn -> Prop) := exists e, f e.
Definition leR (a b : R) := a <= b.
Definition equalR (a b : R) := a = b.
Definition absR := Rabs.
Definition atTarget (u:ErrorFn) := u 3 1 1.
Definition plane (x y z:R) := 2*x+2*y+z=9.
Definition circle (x y z:R) := plane x y z /\ 2*(x^2+y^2+z^2)=9*x.
Definition quad (u:ErrorFn) := exists a b c d e f g h i j:R, forall x y z,
  plane x y z -> u x y z =
    a*x^2+b*y^2+c*z^2+d*x*y+e*x*z+f*y*z+g*x+h*y+i*z+j.
Definition fits (u:ErrorFn) :=
 (-1/1000 <= u 4 0 1 <= 1/250) /\ quad u /\
 forall x y z, circle x y z -> Rabs (u x y z) <= 1/100.
Definition aReply (x y z:R) := (2*z-1)^2/900+(2*x+2*y+z-9)*(x-y)/7.
Definition bReply (x y z:R) := (2*z-1)^2/1000+(2*x+2*y+z-9)*(x-y)/7.
Definition cReply (x y z:R) :=
 (27-8*x-2*z)*(7+2*z)/8100+53*(9*x/2-x^2-y^2-z^2)/4500.
Definition dReply (x y z:R) := 1.
Definition tolerance := 3/100.
Definition low := -83/3600.
Definition high := 11/360.

Definition Close : ErrorFn -> Prop :=
fun u => leR (absR (atTarget u)) tolerance
.

Definition FourLaw : Prop :=
both (both (Close aReply) (negP (fits aReply)))
 (both (both (Close bReply) (fits bReply))
  (both (both (negP (Close cReply)) (fits cReply))
        (both (negP (Close dReply)) (negP (fits dReply)))))
.

Definition SplitLaw : Prop :=
both (someE (fun u => both (fits u) (Close u)))
     (someE (fun u => both (fits u) (negP (Close u))))
.

Definition SignedLaw : Prop :=
allR (fun y => iffP (someE (fun u => both (fits u) (equalR (atTarget u) y)))
                   (both (leR low y) (leR y high)))
.

Definition PriceLaw : Prop :=
allR (fun d => iffP (allE (fun u => implies (fits u) (leR (absR (atTarget u)) d)))
                   (leR high d))
.

Lemma absolute x c : Rabs x <= c -> -c<=x<=c.
Proof. pose proof (Rle_abs x). pose proof (Rle_abs (-x)). rewrite Rabs_Ropp in *. lra. Qed.

Lemma coordinates x y z : circle x y z ->
 ((27-8*x-2*z)/3)^2 + (2*z-1)^2 = 10.
Proof.
  intros [p h]. unfold plane in p.
  replace y with ((9-2*x-z)/2) in h by lra. nra.
Qed.

Lemma bounded a b : a^2+b^2=10 -> -27<=a*(8+b)<=27.
Proof.
  intro h.
  assert (s : 729-(a*(8+b))^2=(b-1)^2*((b+9)^2+8)).
  { rewrite Rpow_mult_distr. replace (a^2) with (10-b^2) by lra. ring. }
  assert (p : 0<=(b-1)^2*((b+9)^2+8)).
  { apply Rmult_le_pos; pose proof (Rle_0_sqr (b-1)); pose proof (Rle_0_sqr (b+9)); unfold Rsqr in *; nra. }
  nra.
Qed.

Definition profile (q s x y z:R) :=
 q * ((27-8*x-2*z)*(7+2*z))/8100 +
 (s+7*q/900)*(9*x/2-x^2-y^2-z^2).

Lemma profile_ok q s : -1<=q<=1 -> -1/1000<=s<=1/250 -> fits (profile q s).
Proof.
  intros unit band. split.
  - unfold profile. split; lra.
  - split.
    + set (d:=s+7*q/900).
      exists (-d),(-d),(-d - 4*q/8100),0,(-16*q/8100),0,(9*d/2-56*q/8100),0,
        (40*q/8100),(189*q/8100). intros x y z _. unfold profile,d. field.
    + intros x y z c. pose proof (bounded _ _ (coordinates x y z c)) as bound.
      destruct c as [p e]. unfold profile.
      replace (9*x/2-x^2-y^2-z^2) with 0 by lra. apply Rabs_le. split; nra.
Qed.

Lemma passB : fits bReply.
Proof.
  split; [unfold bReply; split; lra|]. split.
  - exists 0,0,(4/1000),0,0,0,0,0,(-4/1000),(1/1000).
    intros x y z p. unfold plane in p. unfold bReply. rewrite p. field.
  - intros x y z c. pose proof (coordinates x y z c).
    destruct c as [p _]. unfold plane in p. unfold bReply. rewrite p. apply Rabs_le.
    pose proof (Rle_0_sqr ((27-8*x-2*z)/3)). pose proof (Rle_0_sqr (2*z-1)).
    unfold Rsqr in *. split; nra.
Qed.

Lemma passC : fits cReply.
Proof.
  assert (pointwise : forall x y z, cReply x y z = profile 1 (1/250) x y z)
    by (intros; unfold cReply,profile;field).
  destruct (profile_ok 1 (1/250) ltac:(lra) ltac:(lra)) as [pr [shape loc]].
  split; [rewrite pointwise;assumption|]. split.
  - destruct shape as [a [b [c [d [e [f [g [h [i [j eq]]]]]]]]]].
    exists a,b,c,d,e,f,g,h,i,j. intros. rewrite pointwise. now apply eq.
  - intros. rewrite pointwise. now apply loc.
Qed.

Theorem four_law : FourLaw.
Proof.
  assert (a : ~fits aReply).
  { intros [_ [_ bound]].
    specialize (bound (185/52) (77/52) (-14/13) ltac:(unfold circle,plane;split;lra)).
    unfold aReply in bound. pose proof (absolute _ _ bound). lra. }
  assert (d : ~fits dReply) by (intros [p _]; unfold dReply in p; lra).
  unfold FourLaw,both,negP,Close,leR,absR,atTarget,tolerance.
  split; [split; [unfold aReply;apply Rabs_le;split;lra|assumption]|].
  split; [split; [unfold bReply;apply Rabs_le;split;lra|exact passB]|].
  split; [split; [unfold cReply; rewrite Rabs_pos_eq by lra;lra|exact passC]|].
  split; [unfold dReply;rewrite Rabs_pos_eq by lra;lra|assumption].
Qed.

Theorem split_law : SplitLaw.
Proof.
  destruct four_law as [_ [[b hb] [[c hc] _]]].
  split; [exists bReply|exists cReply]; split; assumption.
Qed.

Lemma sharp u : fits u -> low <= atTarget u <= high.
Proof.
  intros [probe [shape region]].
  pose proof (absolute _ _ (region 2 2 1 ltac:(unfold circle,plane;split;lra))) as a.
  pose proof (absolute _ _ (region (17/4) (-1/4) 1 ltac:(unfold circle,plane;split;lra))) as b.
  assert (eq : atTarget u = 5/18*u 2 2 1 - 16/9*u (17/4) (-1/4) 1 + 5/2*u 4 0 1).
  { destruct shape as [a0 [b0 [c [d [e [f [g [h [i [j q]]]]]]]]]].
    unfold atTarget. rewrite !q by (unfold plane;lra). field. }
  unfold low,high. split;lra.
Qed.

Theorem signed_law : SignedLaw.
Proof.
  intro y. split.
  - intros [u [ok eq]]. unfold equalR in eq. rewrite <-eq. apply sharp. assumption.
  - intros [l h]. unfold leR,low,high in *.
    set (p:=(3600*y+83)/193). exists (profile (2*p-1) (p/200-1/1000)).
    split.
    + apply profile_ok; unfold p; split;lra.
    + unfold equalR,atTarget,profile,p. field.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intro d. unfold iffP,allE,implies,leR,absR. split.
  - intro all. specialize (all cReply passC).
    unfold high,atTarget,cReply in *. rewrite Rabs_pos_eq in all by lra. lra.
  - intros price u ok. destruct (sharp u ok) as [l h].
    unfold low,high in *. apply Rabs_le. split;lra.
Qed.
