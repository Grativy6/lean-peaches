From Stdlib Require Import Ring.
Definition Quad (K:Type) := (K*(K*K))%type.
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
Definition mkQ (a b c:K) : Quad K := (a,(b,c)).
Definition qa (p:Quad K) := fst p.
Definition qb (p:Quad K) := fst (snd p).
Definition qc (p:Quad K) := snd (snd p).

Definition val (p : Quad K) (t : K) :=
  qa p + qb p*t + qc p*t*t.

Definition p1 (a b t : K) :=
  a + b*t.

Definition p2 (a b c t : K) :=
  a + t*p1 b c t.

Definition p3 (a b c d t : K) :=
  a + t*p2 b c d t.

Definition p4 (a b c d e t : K) :=
  a + t*p3 b c d e t.

Definition m0 (p q : Quad K) :=
  qa p*qa q.

Definition m1 (p q : Quad K) :=
  qa p*qb q + qb p*qa q.

Definition m2 (p q : Quad K) :=
  qa p*qc q + qb p*qb q + qc p*qa q.

Definition m3 (p q : Quad K) :=
  qb p*qc q + qc p*qb q.

Definition m4 (p q : Quad K) :=
  qc p*qc q.

Definition mix (a b : K) (p q : Quad K) :=
  mkQ (a*qa p-b*qa q) (a*qb p-b*qb q) (a*qc p-b*qc q).

Theorem first_law (a b s t : K) :
    p1 a b t - p1 a b s = (t-s)*b.
Proof. unfold p1. cbn [fst snd]. ring. Qed.

Theorem second_law (a b c s t : K) :
    p2 a b c t - p2 a b c s = (t-s)*p1 (p1 b c s) c t.
Proof. unfold p2,p1. cbn [fst snd]. ring. Qed.

Theorem third_law (a b c d s t : K) :
    p3 a b c d t - p3 a b c d s = (t-s)*p2 (p2 b c d s) (p1 c d s) d t.
Proof. unfold p3,p2,p1. cbn [fst snd]. ring. Qed.

Theorem fourth_law (a b c d e s t : K) :
    p4 a b c d e t - p4 a b c d e s = (t-s)*p3 (p3 b c d e s) (p2 c d e s) (p1 d e s) e t.
Proof. unfold p4,p3,p2,p1. cbn [fst snd]. ring. Qed.

Theorem products_law (p q r s : Quad K) (t : K) :
    val p t*val q t - val r t*val s t =
      p4 (m0 p q-m0 r s) (m1 p q-m1 r s) (m2 p q-m2 r s) (m3 p q-m3 r s) (m4 p q-m4 r s) t.
Proof. unfold val,m0,m1,m2,m3,m4,p4,p3,p2,p1. cbn [fst snd]. ring. Qed.

Theorem mix_law (a b : K) (p q : Quad K) (t : K) :
    val (mix a b p q) t = a*val p t - b*val q t.
Proof. unfold val,mix,mkQ,qa,qb,qc. cbn [fst snd]. ring. Qed.
End Scalar.
