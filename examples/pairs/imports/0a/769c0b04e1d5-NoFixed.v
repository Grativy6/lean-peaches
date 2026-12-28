(* Independent rejection by two adjacent ordinary counts. No bound on
   the length of a changing history is used here. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import PolynomialRows Tape19 River19 Notebook.
Require RowScale.

Open Scope Z_scope.
Definition before : Z := 169886578666438818014.
Lemma bracket : err before<0 /\ 0<err (before+1).
Proof. vm_compute;split;reflexivity. Qed.
Lemma nonneg : 0<=before.
Proof. unfold before;discriminate. Qed.
Local Opaque before.
Lemma ordered n t : (n<=t)%nat -> err (Z.of_nat n)<=err (Z.of_nat t).
Proof.
  intro L. assert (H : (RowScale.ways n 16<=RowScale.ways t 16)%nat).
  { induction L;[easy|]. rewrite (RowScale.legal m 15). lia. }
  unfold err. rewrite !poly_eq. apply Z.sub_le_mono_r.
  apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|lia].
Qed.
Theorem no_exact n : err (Z.of_nat n)<>0.
Proof.
  destruct bracket as [L U]. assert (P : 0<=before) by apply nonneg.
  destruct (Z_le_dec (Z.of_nat n) before).
  - pose proof (ordered n (Z.to_nat before) ltac:(lia)) as H.
    rewrite Z2Nat.id in H by lia;lia.
  - pose proof (ordered (Z.to_nat (before+1)) n ltac:(lia)) as H.
    rewrite Z2Nat.id in H by lia;lia.
Qed.

Lemma large d : Z.of_nat d<unit 19 d.
Proof. induction d;[easy|rewrite succ,Nat2Z.inj_succ;lia]. Qed.
Lemma limited d x : hits d x -> Z.abs (err x)<unit 19 d -> err x=0.
Proof.
  intros [u E] B. destruct (Z.lt_trichotomy u 0) as [U|[U|U]];
    destruct (Z.abs_spec (err x));nia.
Qed.
Theorem no_fixed n : ~(forall d,agrees d n).
Proof.
  intro H. apply (no_exact n).
  set (d:=Z.to_nat (Z.abs (err (Z.of_nat n)))).
  apply (limited d);[apply actual;easy|].
  pose proof (large d) as L. unfold d in *;rewrite Z2Nat.id in L by lia;easy.
Qed.
Theorem not_one f : book f -> ~(exists n, forall d,f d=(n mod width d)%nat).
Proof.
  intros [_ [H _]] [n E]. apply (no_fixed n). intro d.
  specialize (H d). rewrite E in H. apply transfer in H.
  apply actual. apply (Tape19.lower d (d+2) _ ltac:(lia)). now apply actual.
Qed.
