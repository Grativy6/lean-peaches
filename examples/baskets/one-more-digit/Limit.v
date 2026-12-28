From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition dxBand (a b : Zed) :=
  bothI (sideI (a-2) b) (sideI b (a+2)).

Definition visits (p q : XY Zed) :=
  bothI (dxBand (zx p) (zx q)) (dxBand (zy p) (zy q)).

Open Scope R_scope.
Definition low (p u : XY Zed) (a : XY K) :=
  Inside p a /\ x R a <= x R (image u) /\ y R (image u) <= y R a.
Definition high (p u : XY Zed) (a : XY K) :=
  Inside p a /\ x R (image u) <= x R a /\ y R a <= y R (image u).

Theorem at_site {p u:XY Zed} (h:visits p u) : Inside p (image u).
Proof.
  unfold visits,dxBand,bothI,sideI in h.
  unfold inside,inBand,unitBox,iv,lo,hi,subI,addI,unitI,x,y,image.
  cbn [fst snd]. repeat split;apply IZR_le;lia.
Qed.

Theorem triangle {p q r:XY Zed} {a b c:XY K} (h:positiveT p q r)
    (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) :
    0 < turn (shift a) (shift b) (shift c).
Proof.
  rewrite tilt_area. pose proof (proj1 (tri_band ha hb hc)) as k.
  pose proof (IZR_lt _ _ h). change (0 < IZR (lo (between3 p q r))) in H. lra.
Qed.

Theorem frame {p q r s t:XY Zed} {a b c d e:XY K} (g:convex p q r s t)
    (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) (hd:Inside s d) (he:Inside t e) :
    Turns (shift a) (shift b) (shift c) (shift d) (shift e).
Proof.
  destruct g as [f [h [i [j [k [l [m n]]]]]]].
  exact (conj (triangle f ha hc he) (conj (triangle h hb hc hd) (conj (triangle i ha hb hc)
    (conj (triangle j hc hd he) (conj (triangle k ha hb he) (conj (triangle l ha hb hd)
    (conj (triangle m ha hd he) (triangle n hb hd he)))))))).
Qed.

Theorem cap {p q r s t u v w m n:XY Zed} {a b c d e:XY K} (ok:steady p q r s t)
    (au:visits p u) (bv:visits q v) (cw:visits r w) (dm:visits s m) (en:visits t n)
    (ha:low p u a) (hb:high q v b) (hc:low r w c) (hd:high s m d) (he:low t n e) :
    lead (shift a) (shift b) (shift c) (shift d) (shift e) <=
    lead (shift (image u)) (shift (image v)) (shift (image w)) (shift (image m)) (shift (image n)).
Proof.
  destruct ok as [_ [f [g [h [i j]]]]].
  destruct ha as [ha [xa ya]],hb as [hb [xb yb]],hc as [hc [xc yc]],hd as [hd [xd yd]],he as [he [xe ye]].
  pose proof (at_site au) as na. pose proof (at_site bv) as nb. pose proof (at_site cw) as nc.
  pose proof (at_site dm) as nd. pose proof (at_site en) as ne.
  pose proof (push f hb hc hd he ha na xa ya) as m1.
  pose proof (push g na hc hd he nb hb xb yb) as m2.
  pose proof (push h na nb hd he hc nc xc yc) as m3.
  pose proof (push i na nb nc he nd hd xd yd) as m4.
  pose proof (push j na nb nc nd he ne xe ye) as m5.
  rewrite <- (rotate_law (shift a)) in m1. rewrite <- (rotate_law (shift (image u))) in m1.
  set (a0:=shift (image u)) in *. set (b0:=shift (image v)) in *.
  set (c0:=shift (image w)) in *. set (d0:=shift (image m)) in *.
  assert (r2:lead a0 (shift b) (shift c) (shift d) (shift e)<=lead a0 b0 (shift c) (shift d) (shift e)).
  { rewrite (proj1 (order_law a0 (shift b) _ _ _)),(proj1 (order_law a0 b0 _ _ _)). lra. }
  assert (r3:lead a0 b0 (shift c) (shift d) (shift e)<=lead a0 b0 c0 (shift d) (shift e)).
  { rewrite (proj2 (order_law a0 b0 (shift c) _ _)),(proj2 (order_law a0 b0 c0 _ _)). exact m3. }
  assert (r4:lead a0 b0 c0 (shift d) (shift e)<=lead a0 b0 c0 d0 (shift e)).
  { rewrite (switch_law a0 b0 c0 (shift d)),(switch_law a0 b0 c0 d0). lra. }
  lra.
Qed.
