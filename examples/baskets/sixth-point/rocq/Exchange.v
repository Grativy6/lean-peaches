From Stdlib Require Import Reals Lra Lia.
Require Import SixSamples.
Open Scope R_scope.
Local Abbreviation Point := (Pt R).
Local Abbreviation Curve := (Poly R).
Local Abbreviation atP := (SixSamples.atP R Rplus Rmult).
Local Abbreviation update := (SixSamples.update R Rplus Rmult).
Local Abbreviation poly := (SixSamples.poly R).
Local Abbreviation x := (SixSamples.x R).
Local Abbreviation y := (SixSamples.y R).
Local Abbreviation pt := (SixSamples.pt R).
Local Abbreviation xp := (SixSamples.xp R Rplus).
Local Abbreviation yp := (SixSamples.yp R Rplus).
Local Abbreviation xm := (SixSamples.xm R Rminus).
Local Abbreviation ym := (SixSamples.ym R Rminus).
Local Abbreviation diag := (SixSamples.diag R Rplus).
Local Abbreviation ax := (SixSamples.ax R 1 Rplus Rmult).
Local Abbreviation ay := (SixSamples.ay R 1 Rplus Rmult).



Definition Vanishes (q:Curve) := xx q=0 /\ xy q=0 /\ yy q=0 /\ lx q=0 /\ ly q=0 /\ cc q=0.
Definition Values (q:Curve) (p r s t u v:Point) (a b c d e f:R) :=
  atP q p=a /\ atP q r=b /\ atP q s=c /\ atP q t=d /\ atP q u=e /\ atP q v=f.
Definition Full (p r s t u v:Point) :=
  forall a b c d e f:R, exists q:Curve, Values q p r s t u v a b c d e f.
Definition Unique (p r s t u v:Point) :=
  forall q:Curve, Values q p r s t u v 0 0 0 0 0 0 -> Vanishes q.
Definition Basis (p r s t u v:Point) := Full p r s t u v /\ Unique p r s t u v.
Definition Sample (p:Point) (h:R) (z:Point) :=
  z=p \/ z=xp p h \/ z=xm p h \/ z=yp p h \/ z=ym p h \/ z=diag p h.

Theorem zero_law (q:Curve) (h:Vanishes q) (p:Point) : atP q p=0.
Proof.
  destruct h as [a [b [c [d [e f]]]]]. unfold SixSamples.atP.
  rewrite a,b,c,d,e,f. ring.
Qed.

Theorem stencil_law (p:Point) (h:R) (pos:0<h) :
    Unique p (xp p h) (xm p h) (yp p h) (ym p h) (diag p h).
Proof.
  intros q [a [b [c [d [e f]]]]].
  pose proof (xx_law R 0 1 Rplus Rmult Rminus Ropp RTheory q p h) as u.
  pose proof (xy_law R 0 1 Rplus Rmult Rminus Ropp RTheory q p h) as v.
  pose proof (yy_law R 0 1 Rplus Rmult Rminus Ropp RTheory q p h) as k.
  pose proof (lx_law R 0 1 Rplus Rmult Rminus Ropp RTheory q p h) as l.
  pose proof (ly_law R 0 1 Rplus Rmult Rminus Ropp RTheory q p h) as m.
  rewrite a,b,c in u. rewrite a,b,d,f in v. rewrite a,d,e in k. rewrite b,c in l. rewrite d,e in m.
  unfold two in *. assert (kill:forall A B:R,0<A -> A*B=0 -> B=0).
  { intros A B p0 q0. destruct (Rmult_integral _ _ q0);lra. }
  assert (a0:xx q=0) by (apply (kill ((1+1)*h*h));nra).
  assert (b0:xy q=0) by (apply (kill (h*h));nra).
  assert (c0:yy q=0) by (apply (kill ((1+1)*h*h));nra).
  assert (d0:ax q p=0) by (apply (kill ((1+1)*h));nra).
  assert (e0:ay q p=0) by (apply (kill ((1+1)*h));nra).
  unfold SixSamples.ax in d0. unfold SixSamples.ay in e0.
  unfold SixSamples.atP in a. rewrite a0,b0,c0 in a.
  rewrite a0,b0 in d0. rewrite c0,b0 in e0.
  assert (lx q=0) by lra. assert (ly q=0) by lra.
  rewrite H,H0 in a. repeat split;lra.
Qed.

Theorem detect_law (p:Point) (h:R) (pos:0<h) (q:Curve) (nz:~Vanishes q) :
    exists z:Point, Sample p h z /\ atP q z<>0.
Proof.
  destruct (Req_dec (atP q p) 0) as [v0|ne0].
  2:{ exists p. split. unfold Sample. left. reflexivity. exact ne0. }
  destruct (Req_dec (atP q (xp p h)) 0) as [v1|ne1].
  2:{ exists (xp p h). split. unfold Sample. right. left. reflexivity. exact ne1. }
  destruct (Req_dec (atP q (xm p h)) 0) as [v2|ne2].
  2:{ exists (xm p h). split. unfold Sample. right. right. left. reflexivity. exact ne2. }
  destruct (Req_dec (atP q (yp p h)) 0) as [v3|ne3].
  2:{ exists (yp p h). split. unfold Sample. right. right. right. left. reflexivity. exact ne3. }
  destruct (Req_dec (atP q (ym p h)) 0) as [v4|ne4].
  2:{ exists (ym p h). split. unfold Sample. right. right. right. right. left. reflexivity. exact ne4. }
  destruct (Req_dec (atP q (diag p h)) 0) as [v5|ne5].
  2:{ exists (diag p h). split. unfold Sample. right. right. right. right. right. reflexivity. exact ne5. }
  exfalso. apply nz. apply (stencil_law p h pos q). repeat split;assumption.
Qed.

Theorem initial_law : Basis (0,0) (1,0) (-1,0) (0,1) (0,-1) (1,1).
Proof.
  split.
  - intros a b c d e f.
    exists (poly ((b+c-2*a)/2) (f-b-d+a) ((d+e-2*a)/2) ((b-c)/2) ((d-e)/2) a).
    unfold Values,SixSamples.atP,SixSamples.x,SixSamples.y,SixSamples.poly.
    cbn [fst snd xx xy yy lx ly cc]. repeat split;field.
  - pose proof (stencil_law (0,0) 1 Rlt_0_1) as h.
    unfold SixSamples.xp,SixSamples.xm,SixSamples.yp,SixSamples.ym,SixSamples.diag,
       SixSamples.pt,SixSamples.x,SixSamples.y in h. cbn [fst snd] in h.
    replace (0+1) with 1 in h by ring. replace (0-1) with (-1) in h by ring. exact h.
Qed.

Theorem rotate_law (p r s t u v:Point) (h:Basis p r s t u v) : Basis r s t u v p.
Proof.
  split.
  - intros a b c d e f. destruct (proj1 h f a b c d e) as [q [x1 [x2 [x3 [x4 [x5 x6]]]]]].
    exists q. repeat split;assumption.
  - intros q [x1 [x2 [x3 [x4 [x5 x6]]]]]. apply (proj2 h q). repeat split;assumption.
Qed.

Theorem substitute_law (p r s t u v z:Point) (h:Basis p r s t u v)
    (w:Curve) (row:Values w p r s t u v 1 0 0 0 0 0) (safe:atP w z<>0) :
    Basis z r s t u v.
Proof.
  destruct row as [a1 [a2 [a3 [a4 [a5 a6]]]]].
  pose proof (update_law R 0 1 Rplus Rmult Rminus Ropp RTheory) as up.
  split.
  - intros a b c d e f.
    destruct (proj1 h 0 b c d e f) as [q [_ [b2 [b3 [b4 [b5 b6]]]]]].
    exists (update q w ((a-atP q z)/atP w z)).
    unfold Values. rewrite !up,a2,a3,a4,a5,a6,b2,b3,b4,b5,b6. repeat split;field;auto.
  - intros q [b1 [b2 [b3 [b4 [b5 b6]]]]].
    assert (zero:Vanishes (update q w (-(atP q p)))).
    { apply (proj2 h). unfold Values. rewrite !up,a1,a2,a3,a4,a5,a6,b2,b3,b4,b5,b6. repeat split;ring. }
    pose proof (zero_law _ zero z) as eq. rewrite up,b1,Rplus_0_l in eq.
    assert (p0:atP q p=0) by (destruct (Rmult_integral _ _ eq);lra).
    apply (proj2 h). repeat split;assumption.
Qed.

Theorem exchange_law {p r s t u v:Point} (h:Basis p r s t u v)
    (where0:Point) (step:R) (pos:0<step) :
    exists z:Point, Sample where0 step z /\ Basis r s t u v z.
Proof.
  destruct (proj1 h 1 0 0 0 0 0) as [w row].
  assert (nz:~Vanishes w) by (intro e;pose proof (zero_law _ e p);pose proof (proj1 row);lra).
  destruct (detect_law where0 step pos w nz) as [z [c d]].
  exists z. exact (conj c (rotate_law _ _ _ _ _ _ (substitute_law _ _ _ _ _ _ _ h w row d))).
Qed.
