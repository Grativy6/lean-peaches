(* Each surviving nine-bit ending has a selected thirteen-bit refinement.
   Check the polynomial in that progression once for all later depths. *)
From Stdlib Require Import Arith ZArith Lia List.
Require Import AffineRows OddSteps PolynomialRows WidthCounts SplitRows Suffixes PlanTree46.
Require RowScale AllEndings.
Import ListNotations.
Open Scope nat_scope.

Definition cells : list (nat*nat) := [
  (11,11);(12,11);(14,12);(15,8);(16,8);(17,9);
  (18,10);(19,10);(20,10);(21,12);(22,11);(23,9);
  (24,9);(25,10);(26,12);(27,10);(28,10);(29,15);
  (30,11);(31,8);(32,8);(33,9);(34,10);(35,12);
  (36,11);(37,16);(38,12);(39,10);(40,10);(41,11);
  (42,14);(43,11);(44,11);(45,14);(46,12);(93,15);
  (646,12);(805,16);(1031,10);(2056,10);(3427,12);(4109,14);
  (6*1024+9,11);(6*1024+452,11)].
Definition cell r v := In (r,v) cells.
Definition address r x := r+2^13*x.
Definition valueAt r x := RowScale.ways (address r x) 46.
Fixpoint trim w r q :=
  match w with
  | 0 => q
  | S l => trim l (Nat.div2 r) (twin (Nat.odd r) q)
  end.
Definition branch r := trim 13 r (snd (coefficients 46)).
Definition valid (p:nat*nat) :=
  ((fst p <? 2^13) && (snd p <=? 16) && fits 42 5 13 (branch (fst p)) (live (snd p)))%bool.
Lemma checked : forallb valid cells=true.
Proof. vm_compute;reflexivity. Qed.
Lemma unpack r v : cell r v -> r<2^13 /\ v<=16 /\ fits 42 5 13 (branch r) (live v)=true.
Proof.
  intro h. pose proof (proj1 (forallb_forall _ _) checked (r,v) h) as e.
  unfold valid in e. rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.leb_le in e. tauto.
Qed.
