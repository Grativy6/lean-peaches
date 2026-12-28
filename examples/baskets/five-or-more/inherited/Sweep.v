From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Guard.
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

Definition front (p q r s : XY K) :=
  turn p q r * dy q s.

Definition back (p q r s : XY K) :=
  turn q r s * dy p q.

Definition riseX (p q r s z : XY K) :=
  front p q r s * (dy r s * dy p z) - back p q r s * (dy p r * dy s z).

Definition riseY (p q r s w z : XY K) :=
  front p q r s * (dx r s * dy p z) - back p q r s * (dx p r * dy s z)
    - front p q r s * turn r s w + back p q r s * turn p r w.

Definition ray (a b c u v : K) :=
  a*u*u+b*u*v+c*v*v.

Theorem increment_law (p q r s w z : XY K) :
    lead p q r s z - lead p q r s w = dx w z * riseX p q r s z - dy w z * riseY p q r s w z.
Proof.
  assert (step:forall z:XY K, lead p q r s z =
      front p q r s * turn r s z * dy p z - back p q r s * turn p r z * dy s z).
  { intro a. unfold Guard.lead,Guard.firstW,Guard.secondW,front,back. ring. }
  rewrite !step. unfold riseX,riseY,Guard.turn,Guard.dx,Guard.dy. ring.
Qed.

Theorem rotate_law (p q r s t:XY K) : lead p q r s t = lead q r s t p.
Proof.
  rewrite <-!(minor_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
  unfold minor,triple,xy,diff,Guard.dx,Guard.dy,Guard.x,Guard.y,pair. cbn [fst snd]. ring.
Qed.

Theorem chord_law (p q r s t:XY K) :
    ray (lead p q r s t) (mix p q r s t) (tailQ p q r s t) (dx p t) (dy p t)
      = firstW p q r s t * turn p q t * turn p s t.
Proof.
  unfold ray,Guard.mix,Guard.lead,along,Guard.tailQ,dk,Guard.turn,Guard.dx,Guard.dy. ring.
Qed.

Theorem opposite_law (a b c u v:K) (ha:a<0) (h:0<ray a b c u v) :
    0<deltaQ a b c.
Proof.
  assert (id:deltaQ a b c * (v*v) = (a*u+a*u+b*v)*(a*u+a*u+b*v) - 4*a*ray a b c u v)
    by (unfold Guard.deltaQ,ray;ring).
  assert (ng:4*a*ray a b c u v<0) by nra.
  assert (sq:0<=(a*u+a*u+b*v)*(a*u+a*u+b*v)) by (pose proof (Rle_0_sqr (a*u+a*u+b*v));unfold Rsqr in *;assumption).
  assert (gt:0<deltaQ a b c*(v*v)) by (rewrite id;nra).
  destruct (Rlt_dec 0 (deltaQ a b c));auto.
  assert (0<= -deltaQ a b c*(v*v)) by (apply Rmult_le_pos;nra). nra.
Qed.

Definition Turns (p q r s t:XY K) :=
    0 < turn p r t /\ 0 < turn q r s /\ 0 < turn p q r /\ 0 < turn r s t /\
    0 < turn p q t /\ 0 < turn p q s /\ 0 < turn p s t /\ 0 < turn q s t.

Theorem signs_law (p q r s t:XY K) (h:Turns p q r s t) (m:lead p q r s t <0) : Locus p q r s t.
Proof.
  destruct h as [h1 [h2 [h3 [h4 [h5 [h6 [h7 h8]]]]]]].
  assert (u:0<firstW p q r s t) by (apply Rmult_lt_0_compat;assumption).
  assert (v:0<secondW p q r s t) by (apply Rmult_lt_0_compat;assumption).
  split. exact (incidence_law R 0 1 Rplus Rmult Rminus Ropp RTheory p q r s t).
  split. rewrite (minor_law R 0 1 Rplus Rmult Rminus Ropp RTheory). exact m.
  split.
  - apply (opposite_law _ _ _ (dx p t) (dy p t) m). rewrite chord_law.
    apply Rmult_lt_0_compat. apply Rmult_lt_0_compat;assumption. exact h7.
  - rewrite (determinant_law R 0 1 Rplus Rmult Rminus Ropp RTheory). unfold areaProduct.
    repeat (apply Rmult_lt_0_compat;[|first[assumption|lra]]). assumption.
Qed.

Theorem switch_law (p q r s t:XY K) : lead p q r s t = -lead p q r t s.
Proof.
  rewrite <-!(minor_law R 0 1 Rplus Rmult Rminus Ropp RTheory).
  unfold minor,triple. ring.
Qed.
