(* One-bit lifting by the integer divided difference. A sequence of finite
   witnesses suffices. No completion of the coefficient ring is required. *)
From Stdlib Require Import Arith ZArith List Bool Lia.
Require Import LiftBits WordRows Readings53 Decode53 LocalSamples MoveSamples.
Import ListNotations.
Open Scope Z_scope.

Definition quartic : list Z := [24;14;11;-2;1].
Definition sextic : list Z := [720;444;304;-75;55;-9;1].
Definition octic : list Z := [40320;25584;15980;-4340;3969;-1064;210;-20;1].
Fixpoint slope f x y : Z :=
  match f with []=>0 | _::s =>val s x+y*slope s x y end.

Lemma at4 z : val quartic z=f4 z.
Proof. unfold val,quartic,f4. cbn [fold_right];ring. Qed.
Lemma at6 z : val sextic z=f6 z.
Proof. unfold val,sextic,f6. cbn [fold_right];ring. Qed.
Lemma at8 z : val octic z=f8 z.
Proof. unfold val,octic,f8. cbn [fold_right];ring. Qed.

Lemma difference f x y : val f x-val f y=(x-y)*slope f x y.
Proof.
  induction f as [|a f ih];[change (0-0=(x-y)*0);ring|].
  change (a+x*val f x-(a+y*val f y)=(x-y)*(val f x+y*slope f x y)).
  replace (val f y) with (val f x-(x-y)*slope f x y) by lia. ring.
Qed.

Lemma slope_copy5 f x y s (a:same 5 x s) (b:same 5 y s) :
    same 5 (slope f x y) (slope f s s).
Proof.
  induction f as [|c f ih];[apply refl|]. cbn [slope]. apply plus.
  - now apply val_copy.
  - now apply mul.
Qed.

Definition seed_ok f width loss s :=
  5<=width /\ 0<=loss<=4 /\ (2^(width+loss)|val f s) /\
  exists v,0<=v<=loss /\ (slope f s s) mod (2^(v+1))=2^v.

Lemma div_exact x v (lo:0<=v) (h:x mod 2^(v+1)=2^v) :
    exists u,x=2^v*u /\ u mod 2=1.
Proof.
  pose proof (Z.pow_pos_nonneg 2 (v+1) ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod x (2^(v+1)) ltac:(lia)) as eq.
  rewrite h in eq. exists (1+(x/2^(v+1))*2).
  split;[|rewrite Z.mod_add by lia;reflexivity].
  remember (x/2^(v+1)) as q. rewrite Z.pow_add_r in eq by lia.
  change (2^1) with 2 in eq. nia.
Qed.

Lemma exact_near f x y s v (pv:0<=v<=4)
    (vx:(slope f s s) mod (2^(v+1))=2^v)
    (a:same 5 x s) (b:same 5 y s) :
    exists u,slope f x y=2^v*u /\ u mod 2=1.
Proof.
  pose proof (lower (v+1) 5 _ _ ltac:(lia) (slope_copy5 f x y s a b)) as move.
  apply mod_iff in move;[|lia]. apply div_exact;lia.
Qed.

Lemma below a b z (lo:0<=a<=b) (h:(2^b | z)) : (2^a|z).
Proof.
  eapply Z.divide_trans;[|exact h]. replace b with (a+(b-a)) by lia.
  rewrite Z.pow_add_r by lia. apply Z.divide_factor_l.
Qed.

Theorem deepen f w t s n (seed:seed_ok f w t s) (close:same 5 n s)
    (high:(2^(w+t)|val f n)) : same w n s.
Proof.
  destruct seed as [a [b [p [v [pv dv]]]]].
  destruct (exact_near f n s s v ltac:(lia) dv close (refl _ _)) as [u [eq odd]].
  assert (h:(2^(v+w)|val f n-val f s)).
  { apply (below _ (w+t));[lia|]. apply Z.divide_sub_r;assumption. }
  rewrite difference,eq,Z.pow_add_r in h by lia.
  replace ((n-s)*(2^v*u)) with (2^v*(u*(n-s))) in h by ring.
  apply Z.mul_divide_cancel_l in h;
    [exact (strip w u _ ltac:(lia) odd h)|pose proof (Z.pow_pos_nonneg 2 v ltac:(lia) ltac:(lia));lia].
Qed.

Lemma next f w t s v x p (pw:5<=w) (pt:0<=t<=4) (pv:0<=v<=t)
    (dv:slope f s s mod 2^(v+1)=2^v) (lo:w+t<=p) (near:same w x s)
    (root:(2^p|val f x)) :
    exists y,same w y s /\ (2^(p+1)|val f y).
Proof.
  destruct root as [q eq].
  destruct (Z.eq_dec (q mod 2) 0) as [even|odd].
  - exists x. split;[assumption|]. exists (q/2). rewrite eq,Z.pow_add_r by lia.
    pose proof (Z.div_mod q 2 ltac:(lia)). change (2^1) with 2. nia.
  - set (y:=x+2^(p-v)).
    assert (fresh:same w y s).
    { eapply chain;[|exact near]. unfold y,same.
      replace (x+2^(p-v)-x) with (2^(p-v)) by ring.
      apply (below _ (p-v));[lia|apply Z.divide_refl]. }
    exists y. split;[assumption|].
    destruct (exact_near f y x s v ltac:(lia) dv
        (lower 5 w _ _ ltac:(lia) fresh) (lower 5 w _ _ ltac:(lia) near)) as [u [e m]].
    assert (inc:val f y=(q+u)*2^p).
    { pose proof (difference f y x) as h. rewrite eq,e in h.
      replace (y-x) with (2^(p-v)) in h by (unfold y;ring).
      rewrite Z.mul_assoc,<-Z.pow_add_r in h by lia. replace (p-v+v) with p in h by lia. nia. }
    exists ((q+u)/2). rewrite inc,Z.pow_add_r by lia. change (2^1) with 2.
    assert (div:(q+u) mod 2=0).
    { rewrite Zplus_mod,m. pose proof (Z.mod_pos_bound q 2 ltac:(lia)).
      replace (q mod 2) with 1 by lia. reflexivity. }
    pose proof (Z.div_mod (q+u) 2 ltac:(lia));nia.
Qed.

Theorem lift f w t s (seed:seed_ok f w t s) h (pos:0<=h) :
    exists z,same w z s /\ (2^h|val f z).
Proof.
  destruct seed as [a [b [p [v [pv dv]]]]].
  assert (all:forall j,0<=j->exists x,same w x s /\ (2^(w+t+j)|val f x)).
  { apply (ind0 (fun j=>exists x,same w x s /\ (2^(w+t+j)|val f x))).
    - exists s. split;[apply refl|now rewrite Z.add_0_r].
    - intros j lo [x [near root]]. rewrite Z.add_assoc.
      exact (next f w t s v x (w+t+j) a b pv dv ltac:(lia) near root). }
  destruct (all h pos) as [z [e q]]. exists z. split;[exact e|].
  apply (below h (w+t+h));[lia|exact q].
Qed.
