From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases .
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition tiltY (p q : XY Zed) :=
  totalBand (boxX p q) (timesBand (iv 20 20) (boxY p q)).

Definition tiltT (p q r : XY Zed) :=
  timesBand (iv 20 20) (between3 p q r).

Definition facF (p q r s : XY Zed) :=
  timesBand (tiltT p q r) (tiltY q s).

Definition facB (p q r s : XY Zed) :=
  timesBand (tiltT q r s) (tiltY p q).

Definition riseU (p q r s z : XY Zed) :=
  minusBox (timesBand (facF p q r s) (timesBand (tiltY r s) (tiltY p z)))
           (timesBand (facB p q r s) (timesBand (tiltY p r) (tiltY s z))).

Definition riseV (p q r s z : XY Zed) :=
  totalBand
    (minusBox
     (minusBox (timesBand (facF p q r s) (timesBand (boxX r s) (tiltY p z)))
               (timesBand (facB p q r s) (timesBand (boxX p r) (tiltY s z))))
     (timesBand (facF p q r s) (tiltT r s z)))
    (timesBand (facB p q r s) (tiltT p r z)).

Definition check5 (p q r s z : XY Zed) :=
  bothI (sideI 0 (lo (riseV p q r s z))) (sideI (hi (riseV p q r s z)) (lo (riseU p q r s z))).

Definition steady (p q r s t : XY Zed) :=
  bothI (convex p q r s t) (bothI (check5 q r s t p) (bothI (check5 p r s t q)
    (bothI (check5 p q s t r) (bothI (check5 p q r t s) (check5 p q r s t))))).

Definition shiftZ (p : XY Zed) :=
  pairI (zx p) (zx p + 20 * zy p).

Definition heightZ (p q r s t : XY Zed) :=
  leadI (shiftZ p) (shiftZ q) (shiftZ r) (shiftZ s) (shiftZ t).

Open Scope R_scope.
Definition shift (a : XY K) : XY K := (fst a, fst a+20*snd a).
Theorem tilt_area (a b c:XY K) :
  turn (shift a) (shift b) (shift c) = 20*turn a b c.
Proof. unfold shift,Guard.turn,Guard.dx,Guard.dy,x,y. cbn [fst snd]. ring. Qed.

Local Lemma subI0 {i j:Band} {a b:K} (p:Fits i a) (q:Fits j b) :
    Fits (minusBox i j) (a-b).
Proof. exact (subtract_band R Rminus Rle IZR (ltac:(intros;lra)) minus_IZR p q). Qed.
Local Lemma xx {p q:XY Zed} {a b:XY K} (ha:Inside p a) (hb:Inside q b) :
    Fits (boxX p q) (Guard.dx R Rminus (shift a) (shift b)).
Proof. exact (subI0 (proj1 hb) (proj1 ha)). Qed.
Local Lemma twenty : Fits (iv 20 20) 20.
Proof. split; apply Rle_refl. Qed.
Local Lemma lat {p q:XY Zed} {a b:XY K} (ha:Inside p a) (hb:Inside q b) :
    Fits (tiltY p q) (Guard.dy R Rminus (shift a) (shift b)).
Proof.
  replace (Guard.dy R Rminus (shift a) (shift b)) with
    (Guard.dx R Rminus a b + 20*Guard.dy R Rminus a b) by (unfold Guard.dy,Guard.dx,x,y,shift;cbn [fst snd];ring).
  exact (add_band (xx ha hb) (signed_band twenty (subI0 (proj2 hb) (proj2 ha)))).
Qed.
Local Lemma area {p q r:XY Zed} {a b c:XY K} (ha:Inside p a) (hb:Inside q b) (hc:Inside r c):
    Fits (tiltT p q r) (turn (shift a) (shift b) (shift c)).
Proof. rewrite tilt_area. exact (signed_band twenty (tri_band ha hb hc)). Qed.

Theorem gradient {p q r s z:XY Zed} {a b c d w t:XY K} (ok:check5 p q r s z)
    (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) (hd:Inside s d)
    (hw:Inside z w) (ht:Inside z t) :
    0 < riseY (shift a) (shift b) (shift c) (shift d) (shift w) (shift t) /\
    riseY (shift a) (shift b) (shift c) (shift d) (shift w) (shift t) <
    riseX (shift a) (shift b) (shift c) (shift d) (shift t).
Proof.
  pose proof (signed_band (area ha hb hc) (lat hb hd)) as f.
  pose proof (signed_band (area hb hc hd) (lat ha hb)) as g.
  pose proof (subI0 (signed_band f (signed_band (lat hc hd) (lat ha ht)))
       (signed_band g (signed_band (lat ha hc) (lat hd ht)))) as u.
  pose proof (add_band (subI0 (subI0
       (signed_band f (signed_band (xx hc hd) (lat ha ht)))
       (signed_band g (signed_band (xx ha hc) (lat hd ht))))
       (signed_band f (area hc hd hw)))
       (signed_band g (area ha hc hw))) as v.
  change (Fits (riseU p q r s z) (riseX (shift a) (shift b) (shift c) (shift d) (shift t))) in u.
  change (Fits (riseV p q r s z) (riseY (shift a) (shift b) (shift c) (shift d) (shift w) (shift t))) in v.
  destruct ok as [k l]. pose proof (IZR_lt _ _ k). pose proof (IZR_lt _ _ l).
  destruct v,u. change (0 < IZR (lo (riseV p q r s z))) in H. lra.
Qed.

Theorem push {p q r s z:XY Zed} {a b c d w t:XY K} (ok:check5 p q r s z)
    (ha:Inside p a) (hb:Inside q b) (hc:Inside r c) (hd:Inside s d)
    (hw:Inside z w) (ht:Inside z t) (hx:x R w<=x R t) (hy:y R t<=y R w) :
    lead (shift a) (shift b) (shift c) (shift d) (shift w) <=
    lead (shift a) (shift b) (shift c) (shift d) (shift t).
Proof.
  destruct (gradient ok ha hb hc hd hw ht) as [v u].
  pose proof (increment_law (shift a) (shift b) (shift c) (shift d) (shift w) (shift t)) as e.
  unfold Guard.dx,Guard.dy,x,y in e. cbn [shift fst snd] in e. unfold x,y in hx,hy. nra.
Qed.
