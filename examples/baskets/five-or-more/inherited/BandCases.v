From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Guard Sweep.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation dx := (Guard.dx R Rminus).
Local Abbreviation dy := (Guard.dy R Rminus).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Local Abbreviation mix := (Guard.mix R Rmult Rminus).
Local Abbreviation tailQ := (Guard.tailQ R Rmult Rminus).
Local Abbreviation deltaQ := (Guard.deltaQ R Rplus Rmult Rminus).
Local Abbreviation firstW := (Guard.firstW R Rmult Rminus).
Local Abbreviation secondW := (Guard.secondW R Rmult Rminus).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).

Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Open Scope Z_scope.
Definition minI (a b : Zed) := Z.min a b.
Definition maxI (a b : Zed) := Z.max a b.
Definition pairI (a b : Zed) : XY Zed := (a,b).
Definition bothI (a b : Prop) := a /\ b.
Definition leadI := (Guard.lead Z Z.mul Z.sub).
Definition sideI (a b : Zed) := a < b.

Definition totalBand (a b : Band) :=
  iv (lo a + lo b) (hi a + hi b).

Definition fourBand (a b c d : Zed) :=
  iv (minI (minI a b) (minI c d)) (maxI (maxI a b) (maxI c d)).

Definition timesBand (a b : Band) :=
  fourBand (lo a * lo b) (lo a * hi b) (hi a * lo b) (hi a * hi b).

Definition between3 (p q r : XY Zed) :=
  minusBox (timesBand (boxX q r) (boxY p q)) (timesBand (boxX p q) (boxY q r)).

Definition leftFactor (p q r s : XY Zed) :=
  timesBand (between3 p q r) (boxY q s).

Definition rightFactor (p q r s : XY Zed) :=
  timesBand (between3 q r s) (boxY p q).

Definition across (p q r s z : XY Zed) :=
  minusBox (timesBand (leftFactor p q r s) (timesBand (boxY r s) (boxY p z)))
           (timesBand (rightFactor p q r s) (timesBand (boxY p r) (boxY s z))).

Definition down (p q r s z : XY Zed) :=
  totalBand
    (minusBox
      (minusBox (timesBand (leftFactor p q r s) (timesBand (boxX r s) (boxY p z)))
                (timesBand (rightFactor p q r s) (timesBand (boxX p r) (boxY s z))))
      (timesBand (leftFactor p q r s) (between3 r s z)))
    (timesBand (rightFactor p q r s) (between3 p r z)).

Definition increases (p q r s z : XY Zed) :=
  bothI (sideI 0 (lo (across p q r s z))) (sideI 0 (lo (down p q r s z))).

Definition positiveT (p q r : XY Zed) :=
  sideI 0 (lo (between3 p q r)).

Definition convex (p q r s t : XY Zed) :=
  bothI (positiveT p r t) (bothI (positiveT q r s) (bothI (positiveT p q r)
   (bothI (positiveT r s t) (bothI (positiveT p q t) (bothI (positiveT p q s)
   (bothI (positiveT p s t) (positiveT q s t))))))).

Definition posCorner (p : XY Zed) :=
  pairI (zx p + 1) (zy p - 1).

Definition negCorner (p : XY Zed) :=
  pairI (zx p - 1) (zy p + 1).

Definition steps (p q r s t : XY Zed) :=
  bothI (increases q r s t p) (bothI (increases p r s t q)
   (bothI (increases p q s t r) (bothI (increases p q r t s) (increases p q r s t)))).

Definition limiting (p q r s t : XY Zed) :=
  leadI (posCorner p) (negCorner q) (posCorner r) (negCorner s) (posCorner t).

Definition passes (p q r s t : XY Zed) :=
  bothI (convex p q r s t) (bothI (steps p q r s t) (sideI (limiting p q r s t) 0)).

Open Scope R_scope.
Theorem add_band {i j : Band} {a b:K} (p:Fits i a) (q:Fits j b) :
    Fits (totalBand i j) (a+b).
Proof.
  unfold inBand,totalBand,lo,hi,iv in *. cbn [fst snd] in *.
  rewrite !plus_IZR. destruct p,q. split;lra.
Qed.

Theorem bounds_law (a b c d:Zed) :
    Fits (fourBand a b c d) (IZR a) /\ Fits (fourBand a b c d) (IZR b) /\
    Fits (fourBand a b c d) (IZR c) /\ Fits (fourBand a b c d) (IZR d).
Proof.
  unfold inBand,fourBand,minI,maxI,iv,lo,hi. cbn [fst snd].
  repeat split;apply IZR_le;lia.
Qed.

Theorem interpolate_law (i j:Band) (a b:K) (p:Fits i a)
   (l:Fits j (IZR (lo i)*b)) (r:Fits j (IZR (hi i)*b)) : Fits j (a*b).
Proof.
  destruct p,l,r. destruct (Rle_dec 0 b);split;nra.
Qed.

Theorem signed_band {i j:Band} {a b:K} (p:Fits i a) (q:Fits j b) :
    Fits (timesBand i j) (a*b).
Proof.
  pose proof (bounds_law (lo i*lo j)%Z (lo i*hi j)%Z (hi i*lo j)%Z (hi i*hi j)%Z) as h.
  fold (timesBand i j) in h. rewrite !mult_IZR in h.
  destruct h as [ll [lr [rl rr]]].
  apply (interpolate_law i _ _ _ p).
  - rewrite Rmult_comm. apply (interpolate_law j _ _ _ q);rewrite Rmult_comm;assumption.
  - rewrite Rmult_comm. apply (interpolate_law j _ _ _ q);rewrite Rmult_comm;assumption.
Qed.

Local Lemma sub0 {i j:Band} {a b:K} (p:Fits i a) (q:Fits j b) :
    Fits (minusBox i j) (a-b).
Proof. exact (subtract_band R Rminus Rle IZR (ltac:(intros;lra)) minus_IZR p q). Qed.

Local Lemma x0 {p q:XY Zed} {a b:XY K} (ha:Inside p a) (hb:Inside q b) :
    Fits (boxX p q) (dx a b).
Proof. exact (sub0 (proj1 hb) (proj1 ha)). Qed.
Local Lemma y0 {p q:XY Zed} {a b:XY K} (ha:Inside p a) (hb:Inside q b) :
    Fits (boxY p q) (dy a b).
Proof. exact (sub0 (proj2 hb) (proj2 ha)). Qed.

Theorem tri_band {p q r:XY Zed} {a b c:XY K} (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) :
    Fits (between3 p q r) (turn a b c).
Proof. exact (sub0 (signed_band (x0 hb hc) (y0 ha hb)) (signed_band (x0 ha hb) (y0 hb hc))). Qed.

Local Lemma pos0 {i:Band} {a:K} (h:Fits i a) (p:sideI 0%Z (lo i)) : 0<a.
Proof. destruct h. pose proof (IZR_lt _ _ p). lra. Qed.

Theorem slope_law {p q r s z:XY Zed} {a b c d w t:XY K} (ok:increases p q r s z)
    (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) (hd:Inside s d)
    (hw:Inside z w) (ht:Inside z t) :
    0<riseX a b c d t /\ 0<riseY a b c d w t.
Proof.
  pose proof (signed_band (tri_band ha hb hc) (y0 hb hd)) as f.
  pose proof (signed_band (tri_band hb hc hd) (y0 ha hb)) as g.
  split.
  - exact (pos0 (sub0 (signed_band f (signed_band (y0 hc hd) (y0 ha ht)))
       (signed_band g (signed_band (y0 ha hc) (y0 hd ht)))) (proj1 ok)).
  - exact (pos0 (add_band (sub0 (sub0
       (signed_band f (signed_band (x0 hc hd) (y0 ha ht)))
       (signed_band g (signed_band (x0 ha hc) (y0 hd ht))))
       (signed_band f (tri_band hc hd hw)))
       (signed_band g (tri_band ha hc hw))) (proj2 ok)).
Qed.

Theorem push_law {p q r s z:XY Zed} {a b c d w t:XY K} (ok:increases p q r s z)
    (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) (hd:Inside s d)
    (hw:Inside z w) (ht:Inside z t) (hx:Guard.x R w <= Guard.x R t) (hy:Guard.y R t <= Guard.y R w) :
    lead a b c d w <= lead a b c d t.
Proof.
  destruct (slope_law ok ha hb hc hd hw ht) as [u v].
  pose proof (increment_law a b c d w t) as eq. unfold Guard.dx,Guard.dy in eq. nra.
Qed.

Definition image (p:XY Zed) : XY K := (IZR (zx p),IZR (zy p)).
Theorem corners_law {p:XY Zed} {w:XY K} (h:Inside p w) :
    Inside p (image (posCorner p)) /\ Inside p (image (negCorner p)) /\
    Guard.x R w <= Guard.x R (image (posCorner p)) /\ Guard.y R (image (posCorner p)) <= Guard.y R w /\
    Guard.x R (image (negCorner p)) <= Guard.x R w /\ Guard.y R w <= Guard.y R (image (negCorner p)).
Proof.
  unfold inside,inBand,unitBox,iv,lo,hi,posCorner,negCorner,image,pairI,zx,zy,Guard.x,Guard.y,
    addI,subI,unitI in *. cbn [fst snd] in *.
  repeat first [rewrite plus_IZR in *|rewrite minus_IZR in *].
  destruct h as [[a b] [c d]]. repeat split;lra.
Qed.

Theorem order_law (p q r s t:XY K) : lead p q r s t = -lead p r s t q /\
    lead p q r s t = lead p q s t r.
Proof.
  rewrite <-!(minor_law R 0 1 Rplus Rmult Rminus Ropp RTheory). unfold minor,triple. split;ring.
Qed.

Theorem summit_law {p q r s t:XY Zed} {a b c d e:XY K}
    (cert:steps p q r s t) (ha:Inside p a) (hb:Inside q b)
    (hc:Inside r c) (hd:Inside s d) (he:Inside t e) :
    lead a b c d e <= IZR (limiting p q r s t).
Proof.
  destruct cert as [f [g [h [i j]]]].
  destruct (corners_law ha) as [na [_ [xa [ya _]]]].
  destruct (corners_law hb) as [_ [nb [_ [_ [xb yb]]]]].
  destruct (corners_law hc) as [nc [_ [xc [yc _]]]].
  destruct (corners_law hd) as [_ [nd [_ [_ [xd yd]]]]].
  destruct (corners_law he) as [ne [_ [xe [ye _]]]].
  pose proof (push_law f hb hc hd he ha na xa ya) as m1.
  pose proof (push_law g na hc hd he nb hb xb yb) as m2.
  pose proof (push_law h na nb hd he hc nc xc yc) as m3.
  pose proof (push_law i na nb nc he nd hd xd yd) as m4.
  pose proof (push_law j na nb nc nd he ne xe ye) as m5.
  set (a0:=image (posCorner p)) in *.
  set (b0:=image (negCorner q)) in *.
  set (c0:=image (posCorner r)) in *.
  set (d0:=image (negCorner s)) in *.
  set (e0:=image (posCorner t)) in *.
  assert (u: lead a b c d e <= lead a0 b c d e).
  { rewrite (rotate_law a b c d e),(rotate_law a0 b c d e). exact m1. }
  assert (v: lead a0 b c d e <= lead a0 b0 c d e).
  { rewrite (proj1 (order_law a0 b c d e)),(proj1 (order_law a0 b0 c d e)). lra. }
  assert (w: lead a0 b0 c d e <= lead a0 b0 c0 d e).
  { rewrite (proj2 (order_law a0 b0 c d e)),(proj2 (order_law a0 b0 c0 d e)). exact m3. }
  assert (y: lead a0 b0 c0 d e <= lead a0 b0 c0 d0 e).
  { rewrite (switch_law a0 b0 c0 d e),(switch_law a0 b0 c0 d0 e). lra. }
  assert (cast:lead a0 b0 c0 d0 e0 = IZR (limiting p q r s t)).
  { unfold limiting,leadI,Guard.lead,Guard.firstW,Guard.secondW,Guard.turn,Guard.dx,Guard.dy,
      a0,b0,c0,d0,e0,image,Guard.x,Guard.y,zx,zy. cbn [fst snd].
    repeat first [rewrite minus_IZR|rewrite mult_IZR]. reflexivity. }
  rewrite <-cast. lra.
Qed.

Theorem box_law {p q r s t:XY Zed} {a b c d e:XY K}
    (cert:passes p q r s t) (ha:Inside p a) (hb:Inside q b)
    (hc:Inside r c) (hd:Inside s d) (he:Inside t e) :
    Locus a b c d e.
Proof.
  destruct cert as [[s1 [s2 [s3 [s4 [s5 [s6 [s7 s8]]]]]]] [cert0 v]].
  apply Sweep.signs_law.
  - unfold Turns. repeat split.
    + exact (pos0 (tri_band ha hc he) s1).
    + exact (pos0 (tri_band hb hc hd) s2).
    + exact (pos0 (tri_band ha hb hc) s3).
    + exact (pos0 (tri_band hc hd he) s4).
    + exact (pos0 (tri_band ha hb he) s5).
    + exact (pos0 (tri_band ha hb hd) s6).
    + exact (pos0 (tri_band ha hd he) s7).
    + exact (pos0 (tri_band hb hd he) s8).
  - exact (Rle_lt_trans _ _ _ (summit_law cert0 ha hb hc hd he) (IZR_lt _ _ v)).
Qed.
