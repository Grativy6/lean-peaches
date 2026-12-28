(* The normalized count is 20! times the original Pascal sum. Its
   input is partitioned by the low eight bits. *)
From Stdlib Require Import List ZArith Bool Lia Arith PeanoNat.
Require Import PolynomialRows SplitRows AffineRows OddSteps OrbitCounts FitWord.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Definition bill (d:nat) := (18+d)%nat.
Definition P x := poly 20 x.
Definition pass d x := (bits (bill d)|P x).
Definition ob n := Z.of_nat n.
Definition counts d n := Nat.divide (2^d) (RowScale.ways n 20).
Lemma original d n : counts d n <-> pass d (ob n).
Proof.
  unfold pass,P,bill,ob. rewrite poly_eq,concat.
  assert (F : fact 20=bits 18*(2*4640392319062+1)) by (vm_compute;reflexivity).
  rewrite F. assert (K : counts d n <-> (bits d|Z.of_nat (RowScale.ways n 20))).
  { unfold counts,bits. change (2^Z.of_nat d) with (Z.of_nat 2^Z.of_nat d).
    rewrite <-Nat2Z.inj_pow. split;[apply cast_div|].
    intro H. apply Z.mod_divide in H.
    - rewrite <-Nat2Z.inj_mod in H. apply Nat.Lcm0.mod_divide;lia.
    - assert ((2^d)%nat<>0%nat) by (apply Nat.pow_nonzero;lia);lia. }
  rewrite K. split.
  - intros [u U]. exists ((2*4640392319062+1)*u). rewrite U;ring.
  - intros [u U]. apply (discard _ 4640392319062). exists u.
    apply (proj1 (Z.mul_cancel_l _ _ (bits 18) (nonzero _))). nia.
Qed.
Lemma relax d e x : (d<=e)%nat -> pass e x -> pass d x.
Proof. unfold pass,bill;intros;apply (lower _ (18+e)%nat);easy || lia. Qed.

Definition base := snd (coefficients 20).
Definition place r i := r+bits 8*i.
Definition cell r := expand r (bits 8) base.
Lemma at_cell r i : P (place r i)=value (cell r) i.
Proof. unfold cell. rewrite expand_at. symmetry;apply value_pair. Qed.
Definition calm l :=
  match l with
  | x::xs=> (Nat.ltb (depth x) 27 && exact_bit (depth x) x &&
             forallb (high (S (depth x))) xs)%bool
  | _=>false end.
Definition rising l :=
  match l with
  | _::b::_=> (Nat.leb (depth b) 27 && good (depth b) l)%bool
  | _=>false end.
Definition law r := (forallb (high 22) (tl (cell r)) && (calm (cell r) || rising (cell r)))%bool.
Lemma grid : forallb (fun i=>law (Z.of_nat i)) (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma every r : 0<=r<256 -> law r=true.
Proof.
  intro L. pose proof grid as H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat r) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in H by lia;easy.
Qed.
