From Stdlib Require Import NArith List Bool Lia PeanoNat.
Require Import Layouts.
Import ListNotations.
Open Scope N_scope.



(* X1 is the least significant bit. All four y changes are implicit. *)
Definition common : N := 1+2+4+8.
Definition a : N := N.lor common 16.
Definition b : N := N.lor common 128.
Definition c : N := N.lor common 256.
Definition joined : N := N.lor (N.lor a b) c.
Definition key : N := 1+4+16+128+256.

Definition raised (m:N) : nat :=
  (1 * (if subset 1%N m then 1 else 0) +
   2 * (if subset 2%N m then 1 else 0) +
   4 * (if subset 4%N m then 1 else 0) +
   8 * (if subset 8%N m then 1 else 0) +
   16 * (if subset 16%N m then 1 else 0) +
   32 * (if subset 32%N m then 1 else 0) +
   64 * (if subset 64%N m then 1 else 0) +
   128 * (if subset 128%N m then 1 else 0) +
   256 * (if subset 256%N m then 1 else 0) +
   512 * (if subset 512%N m then 1 else 0) +
   1024 * (if subset 1024%N m then 1 else 0))%nat.

Theorem rebuild_law (m:N) (h:m<2048) : raised m=N.to_nat m.
Proof.
  assert (z:forallb (fun t=>Nat.eqb (raised t) (N.to_nat t)) grid=true).
  { vm_compute. reflexivity. }
  pose proof (proj1 (forallb_forall _ _) z m (proj2 (grid_law m) h)) as k.
  apply Nat.eqb_eq. exact k.
Qed.

Theorem cap_law (m n:N) (h:m<2048) (k:n<2048) : N.lor m n<2048.
Proof.
  assert (q:N.lor m n mod 2048=N.lor m n).
  { change (N.lor m n mod 2^11=N.lor m n).
    rewrite <-N.land_ones,N.land_lor_distr_l,!N.land_ones.
    rewrite (N.mod_small m (2^11) h),(N.mod_small n (2^11) k). reflexivity. }
  rewrite <-q at 1. apply N.mod_lt. discriminate.
Qed.

Theorem left_law (m n:N) : subset m (N.lor m n)=true.
Proof.
  unfold subset. apply N.eqb_eq. apply N.bits_inj. intro i.
  rewrite N.land_spec,N.lor_spec. destruct (N.testbit m i);reflexivity.
Qed.

Theorem right_law (m n:N) : subset n (N.lor m n)=true.
Proof. rewrite N.lor_comm. apply left_law. Qed.

Theorem grow_law (m n:N) (h:m<2048) (k:n<2048) (s:subset m n=true) (diff:m<>n) :
    (weight m < weight n)%nat.
Proof.
  assert (le:forall v:N, ((if subset v m then 1 else 0) <= (if subset v n then 1 else 0))%nat).
  { intros v. destruct (subset v m) eqn:z.
    - rewrite (trans_law _ _ _ z s). lia.
    - lia. }
  pose proof (rebuild_law m h) as u. pose proof (rebuild_law n k) as v.
  pose proof (le 1) as h0.
  pose proof (le 2) as h1.
  pose proof (le 4) as h2.
  pose proof (le 8) as h3.
  pose proof (le 16) as h4.
  pose proof (le 32) as h5.
  pose proof (le 64) as h6.
  pose proof (le 128) as h7.
  pose proof (le 256) as h8.
  pose proof (le 512) as h9.
  pose proof (le 1024) as h10.
  unfold raised in u,v. unfold weight. lia.
Qed.

Theorem records_law : a=31 /\ b=143 /\ c=271 /\ joined=415 /\ key=405 /\
    weight a=5%nat /\ weight b=5%nat /\ weight c=5%nat /\
    weight (N.lor a b)=6%nat /\ weight (N.lor a c)=6%nat /\ weight (N.lor b c)=6%nat /\ weight joined=7%nat /\
    a<>b /\ b<>c /\ a<>c.
Proof. vm_compute. repeat split;congruence. Qed.

Theorem winner_law : filter (fun t=>subset t joined) winners=[key] /\
    subset key joined=true /\ existsb (N.eqb key) winners=true /\ five key=true.
Proof. vm_compute. repeat split;reflexivity. Qed.

Theorem shields_law : filter (fun t=>subset (N.lor a b) t) maximal=[255] /\
    filter (fun t=>subset (N.lor a c) t) maximal=[383] /\
    filter (fun t=>subset (N.lor b c) t) maximal=[495].
Proof. vm_compute. repeat split;reflexivity. Qed.

Theorem common_law : weight (N.land (N.land a b) c)=4%nat /\ N.land a b=common /\ N.land a c=common /\ N.land b c=common /\
    weight (N.land key common)=2%nat /\ subset key (N.lor a b)=false /\
    subset key (N.lor a c)=false /\ subset key (N.lor b c)=false.
Proof. vm_compute. repeat split;reflexivity. Qed.
