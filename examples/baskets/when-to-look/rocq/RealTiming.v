From Stdlib Require Import Reals Lra Lia.
Require Import Timing TimedGuard.
Open Scope R_scope.


(* Specialization of the closed ordered-ring result to the standard real numbers.
   This small optional file has its own assumption report. *)
Theorem real_threshold (n : nat) : SharpAt R 0 Rplus Rmult Rminus Rle Rlt IZR n.
Proof.
  apply (sharp_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rle Rlt IZR).
  all: try exact IZR_lt.
  all: try exact IZR_le.
  all: try exact minus_IZR.
  all: try exact mult_IZR.
  all: try reflexivity.
  all: intros;nra.
Qed.

Theorem eleven_real (p q r s t:XY R)
    (inside : Timing.Taken R Rle IZR 125%Z 444%Z 828%Z p q r s t) :
    Certified R 0 Rplus Rmult Rminus Rlt p q r s t.
Proof.
  destruct (real_threshold 11) as [[h _]|[[_ [_ [_ [_ [_ [_ fits]]]]]]|[h _]]].
  - lia.
  - exact (fits p q r s t inside).
  - lia.
Qed.

Theorem real_boxes (k:nat) (p q r s t:XY R)
    (inside : Timing.Five R Rmult Rle IZR (TimedReports.tenPow k) p q r s t) :
    Certified R 0 Rplus Rmult Rminus Rlt p q r s t.
Proof.
  destruct (real_threshold (12+k)) as [[h _]|[[u _]|[_ [j [h [_ fits]]]]]].
  - lia.
  - lia.
  - assert (j=k) by lia. subst j. exact (fits _ _ _ _ _ inside).
Qed.

Theorem real_unique (k:nat) (p q r s t:XY R) (a b c d e:R)
    (inside : Timing.Five R Rmult Rle IZR (TimedReports.tenPow k) p q r s t)
    (h:evalQ R Rplus Rmult a b c d e (diff R Rminus p q)=0 /\
       evalQ R Rplus Rmult a b c d e (diff R Rminus p r)=0 /\
       evalQ R Rplus Rmult a b c d e (diff R Rminus p s)=0 /\
       evalQ R Rplus Rmult a b c d e (diff R Rminus p t)=0) :
    let A:=lead R Rmult Rminus p q r s t in
    A*b=a*mix R Rmult Rminus p q r s t /\ A*c=a*tailQ R Rmult Rminus p q r s t /\
    A*d=a*linX R Rmult Rminus p q r s t /\ A*e=a*linY R Rmult Rminus p q r s t.
Proof.
  assert (kill:forall m u:R, m<0 -> u*m=0 -> u=0).
  { intros m u neg eqn. destruct (Rmult_integral _ _ eqn);lra. }
  exact (TimedGuard.uniqueness_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt kill
          p q r s t a b c d e (real_boxes k p q r s t inside) h).
Qed.

Theorem eleven_unique (p q r s t:XY R) (a b c d e:R)
    (inside : Timing.Taken R Rle IZR 125%Z 444%Z 828%Z p q r s t)
    (h:evalQ R Rplus Rmult a b c d e (diff R Rminus p q)=0 /\
       evalQ R Rplus Rmult a b c d e (diff R Rminus p r)=0 /\
       evalQ R Rplus Rmult a b c d e (diff R Rminus p s)=0 /\
       evalQ R Rplus Rmult a b c d e (diff R Rminus p t)=0) :
    let A:=lead R Rmult Rminus p q r s t in
    A*b=a*mix R Rmult Rminus p q r s t /\ A*c=a*tailQ R Rmult Rminus p q r s t /\
    A*d=a*linX R Rmult Rminus p q r s t /\ A*e=a*linY R Rmult Rminus p q r s t.
Proof.
  assert (kill:forall m u:R, m<0 -> u*m=0 -> u=0).
  { intros m u neg eqn. destruct (Rmult_integral _ _ eqn);lra. }
  exact (TimedGuard.uniqueness_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt kill
          p q r s t a b c d e (eleven_real p q r s t inside) h).
Qed.
