(* Absence tests. Reuse the Pascal transition from #143. A single pass
   through a period can reject two targets without storing its image. *)
From Stdlib Require Import ZArith Lia List Bool Arith.
Require Import ResidueRow TurnsScreen LiftLabels.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint omit (fuel:nat) q x y xs : bool :=
  match fuel with
  | O=>true
  | S k=> let h:=hd 0 xs in
    if (h =? x) || (h =? y) then false else omit k q x y (advance q xs)
  end.

Lemma skips k q x y m i (lo:0<q) (inside:(m<=i<m+k)%nat)
    (pass:omit k q x y (state q m 16)=true) : val q i 16<>x /\ val q i 16<>y.
Proof.
  revert m inside pass. induction k as [|k ih];intros m ins h;[lia|].
  cbn [omit] in h. rewrite lead,advances in h by lia.
  destruct ((val q m 16 =? x) || (val q m 16 =? y)) eqn:read;[discriminate|].
  destruct (Nat.eq_dec m i) as [->|e].
  - now rewrite Bool.orb_false_iff,!Z.eqb_neq in read.
  - exact (ih (S m) ltac:(lia) h).
Qed.

Definition absent q x y :=
   trial q && omit (Z.to_nat q) q x y (state q O 16).
Lemma nowhere q x y (test:absent q x y=true) n :
   val q n 16<>x /\ val q n 16<>y.
Proof.
  unfold absent in test;apply Bool.andb_true_iff in test as [pr no].
  destruct (prime_ok q pr) as [big prime].
  pose proof (skips (Z.to_nat q) q x y O (n mod Z.to_nat q)%nat ltac:(lia)
    ltac:(pose proof (Nat.mod_upper_bound n (Z.to_nat q) ltac:(lia));lia) no) as pair.
  assert (eq:val q n 16=val q (n mod Z.to_nat q) 16).
  { unfold val. pose proof (row_digit (Z.to_nat q) n 16 prime ltac:(lia)) as v.
    apply (f_equal Z.of_nat) in v. rewrite !Nat2Z.inj_mod,!Z2Nat.id in v by lia. exact v. }
  now rewrite eq.
Qed.

Lemma no11 : absent 2179 2056 2056=true. Proof. vm_compute;reflexivity. Qed.
Lemma no13 : absent 15887 3668 3668=true. Proof. vm_compute;reflexivity. Qed.
Lemma no127 : absent 9907 9535 9535=true. Proof. vm_compute;reflexivity. Qed.
