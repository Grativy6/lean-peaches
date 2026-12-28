From Stdlib Require Import Ring.
Definition Pt (K:Type) := (K*K)%type.
Record Poly (K:Type) := build {
  xx:K; xy:K; yy:K; lx:K; ly:K; cc:K
}.
Arguments xx {K}.
Arguments xy {K}.
Arguments yy {K}.
Arguments lx {K}.
Arguments ly {K}.
Arguments cc {K}.
Section Scalar.
Variable K : Type.
Variables zero one : K.
Variables plus times minus : K -> K -> K.
Variable neg : K -> K.
Variable law : ring_theory zero one plus times minus neg eq.
Add Ring local_ring : law.
Local Infix "+" := plus.
Local Infix "*" := times.
Local Infix "-" := minus.
Local Notation "- a" := (neg a).
Definition x (p : Pt K) := fst p.
Definition y (p : Pt K) := snd p.
Definition pt (a b : K) : Pt K := (a,b).
Definition poly (a b c d e f : K) := build K a b c d e f.
Definition two : K := one+one.

Definition atP (q : Poly K) (p : Pt K) :=
  xx q*x p*x p + xy q*x p*y p + yy q*y p*y p + lx q*x p + ly q*y p + cc q.

Definition xp (p : Pt K) (h : K) :=
  pt (x p+h) (y p).

Definition xm (p : Pt K) (h : K) :=
  pt (x p-h) (y p).

Definition yp (p : Pt K) (h : K) :=
  pt (x p) (y p+h).

Definition ym (p : Pt K) (h : K) :=
  pt (x p) (y p-h).

Definition diag (p : Pt K) (h : K) :=
  pt (x p+h) (y p+h).

Definition ax (q : Poly K) (p : Pt K) :=
  two*xx q*x p + xy q*y p + lx q.

Definition ay (q : Poly K) (p : Pt K) :=
  two*yy q*y p + xy q*x p + ly q.

Definition update (q r : Poly K) (u : K) :=
  poly (xx q+u*xx r) (xy q+u*xy r) (yy q+u*yy r)
       (lx q+u*lx r) (ly q+u*ly r) (cc q+u*cc r).

Definition lines (a b c d e f : K) :=
  poly (a*d) (a*e+b*d) (b*e) (a*f+c*d) (b*f+c*e) (c*f).

Definition linear (a b c : K) (p : Pt K) :=
  a*x p+b*y p+c.

Theorem xx_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (xp p h)+atP q (xm p h)-two*atP q p = two*h*h*xx q.
Proof. unfold atP,xp,xm,two,pt,x,y. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.

Theorem yy_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (yp p h)+atP q (ym p h)-two*atP q p = two*h*h*yy q.
Proof. unfold atP,yp,ym,two,pt,x,y. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.

Theorem xy_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (diag p h)-atP q (xp p h)-atP q (yp p h)+atP q p = h*h*xy q.
Proof. unfold atP,diag,xp,yp,pt,x,y. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.

Theorem lx_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (xp p h)-atP q (xm p h) = two*h*ax q p.
Proof. unfold atP,xp,xm,ax,two,pt,x,y. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.

Theorem ly_law (q : Poly K) (p : Pt K) (h : K) :
    atP q (yp p h)-atP q (ym p h) = two*h*ay q p.
Proof. unfold atP,yp,ym,ay,two,pt,x,y. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.

Theorem update_law (q r : Poly K) (u : K) (p : Pt K) :
    atP (update q r u) p = atP q p + u*atP r p.
Proof. unfold atP,update,poly. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.

Theorem lines_law (a b c d e f : K) (p : Pt K) :
    atP (lines a b c d e f) p = linear a b c p * linear d e f p.
Proof. unfold atP,lines,poly,linear. cbn [fst snd xx xy yy lx ly cc]. ring. Qed.
End Scalar.
