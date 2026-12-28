From Stdlib Require Import Reals Lra Lia.
Require Import BorrowedDigit TenGuard.
Open Scope R_scope.


(* Specialization of the closed ordered-ring result to the standard real numbers.
   This small optional file has its own assumption report. *)
Theorem real_threshold (n : nat) : FourCases R 0 Rplus Rmult Rminus Rle Rlt IZR n.
Proof.
  apply (precision_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rle Rlt IZR).
  all: try exact IZR_lt.
  all: try exact IZR_le.
  all: try exact minus_IZR.
  all: try exact mult_IZR.
  all: try reflexivity.
  all: intros;first [apply Rle_dec | lra | nra].
Qed.

Theorem ten_real (p q r s t:XY R)
    (inside : BorrowedDigit.Taken R Rle IZR 58%Z 1724%Z 5234%Z 8281%Z 9942%Z p q r s t) :
    Certified R 0 Rplus Rmult Rminus Rlt p q r s t.
Proof.
  destruct (real_threshold 10) as [[h _]|[[_ [_ f]]|[[h _]|[h _]]]].
  - lia.
  - destruct f as [_ [_ [_ [_ [_ [_ fits]]]]]]. exact (fits p q r s t inside).
  - lia.
  - lia.
Qed.

Theorem real_boxes (k:nat) (p q r s t:XY R)
    (inside : BorrowedDigit.Five R Rmult Rle IZR (TenReports.tenPow k) p q r s t) :
    Certified R 0 Rplus Rmult Rminus Rlt p q r s t.
Proof.
  destruct (real_threshold (12+k)) as [[h _]|[[u _]|[[v _]|[_ [j [h [_ fits]]]]]]].
  - lia.
  - lia.
  - lia.
  - assert (j=k) by lia. subst j. exact (fits _ _ _ _ _ inside).
Qed.

Theorem real_unique (k:nat) (p q r s t:XY R) (a b c d e:R)
    (inside : BorrowedDigit.Five R Rmult Rle IZR (TenReports.tenPow k) p q r s t)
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
  exact (TenGuard.uniqueness_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt kill
          p q r s t a b c d e (real_boxes k p q r s t inside) h).
Qed.

Theorem ten_unique (p q r s t:XY R) (a b c d e:R)
    (inside : BorrowedDigit.Taken R Rle IZR 58%Z 1724%Z 5234%Z 8281%Z 9942%Z p q r s t)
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
  exact (TenGuard.uniqueness_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt kill
          p q r s t a b c d e (ten_real p q r s t inside) h).
Qed.
