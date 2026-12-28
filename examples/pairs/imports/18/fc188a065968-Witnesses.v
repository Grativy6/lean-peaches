(* Each row supplies a residue, its input precision, the address,
   the parent depth, then four normalized readings in tree order. *)
From Stdlib Require Import List ZArith Arith Lia Bool.
Require Import ShortChecks FourSites ScanWidth.
Import ListNotations.
Open Scope nat_scope.

Definition cases : list Stamp := [
  mark 14 7 10 6 8 10 10 12;
  mark 27 10 10 6 8 14 10 11;
  mark 29 12 18 11 17 19 19 21;
  mark 46 7 10 6 8 11 10 11;
  mark 78 13 138 9 16 19 20 21;
  mark 91 7 10 6 8 11 10 11;
  mark 110 8 10 6 8 12 10 11;
  mark 123 7 10 6 8 10 10 12;
  mark 155 8 10 6 8 12 10 11;
  mark 187 9 138 7 10 13 14 15;
  mark 206 9 138 7 10 13 14 15;
  mark 238 8 10 6 8 12 10 11;
  mark 283 9 10 6 8 13 10 11;
  mark 315 9 138 7 10 13 15 14;
  mark 334 9 138 7 10 13 15 14;
  mark 443 11 138 7 10 13 14 17;
  mark 462 11 394 8 13 16 18 17;
  mark 539 10 10 6 8 14 10 11;
  mark 571 11 138 7 10 13 17 14;
  mark 974 11 394 8 13 16 17 18;
  mark 1012 12 18 11 17 20 19 20;
  mark 1053 14 18 11 17 22 19 20;
  mark 1102 11 138 8 13 16 18 17;
  mark 1467 11 138 7 10 13 14 17;
  mark 1486 14 394 8 13 16 21 17;
  mark 1595 11 138 7 10 13 17 14;
  mark 1614 11 138 8 13 16 17 18;
  mark 1998 13 906 9 16 19 21 20;
  mark 2036 14 4114 12 19 22 24 23
].
Theorem pass_all : forallb passes cases = true.
Proof. vm_compute;reflexivity. Qed.

Definition names s k := k mod 2^(width s)=residue s.
Lemma early s k : names s k -> ending k (residue s) (width s).
Proof.
  intro H. unfold names in H. exists (k/2^width s).
  pose proof (Nat.div_mod k (2^width s) ltac:(apply Nat.pow_nonzero;lia)). nia.
Qed.
Theorem every k s : In s cases -> names s k -> shortage k.
Proof.
  intros H N. apply (stamp_ok s k);[|exact (early _ _ N)].
  apply (proj1 (forallb_forall _ _) pass_all);assumption.
Qed.
