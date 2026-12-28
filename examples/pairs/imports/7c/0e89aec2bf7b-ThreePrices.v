(* Read the Gen 1 seeds modulo 2^11, 2^23, 2^25. Their provenance is
   Roots4, Roots6, Roots8. The checks below need no assumption on them. *)
From Stdlib Require Import List ZArith Arith Lia.
Require Import PolynomialRows HeightSteps.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Definition four := [1988;1033;1618;1507].
Definition six := [7351971;1848900;3897125;1941382;7574634;2551821].
Definition eight := [29095944;27787281;23359778;12150595;23768708;28319493;20211206;3079175].

Lemma start4 : floor_row 4 8 483.
Proof. apply (jumped 4 3 8 1 0 four);vm_compute;reflexivity. Qed.
Lemma start6 : floor_row 6 12 1829.
Proof. apply (jumped 6 4 12 1 0 six);vm_compute;reflexivity. Qed.
Lemma start8 : floor_row 8 16 7941.
Proof. apply (jumped 8 7 16 1 0 eight);vm_compute;reflexivity. Qed.
Lemma next6 : floor_row 6 19 227109.
Proof. apply (jumped 6 4 19 1 0 six);vm_compute;reflexivity. Qed.
Lemma next8 : floor_row 8 18 291106.
Proof. apply (jumped 8 7 18 1 0 eight);vm_compute;reflexivity. Qed.

Lemma cross4 : gate 4 26 8.
Proof. apply (high _ _ _ _ start4). vm_compute;split;discriminate. Qed.
Lemma cross6 : gate 6 72 19.
Proof. apply (high _ _ _ _ next6). vm_compute;split;discriminate. Qed.
Lemma cross8 : gate 8 101 18.
Proof. apply (high _ _ _ _ next8). vm_compute;split;discriminate. Qed.

Theorem price4 d : gate 4 26 d <-> (8<=d)%nat.
Proof. apply (price 4 7 82 26 cross4);vm_compute;reflexivity. Qed.
Theorem price6 d : gate 6 72 d <-> (19<=d)%nat.
Proof. apply (price 6 18 11939 72 cross6);vm_compute;reflexivity. Qed.
Theorem price8 d : gate 8 101 d <-> (18<=d)%nat.
Proof. apply (price 8 17 7941 101 cross8);vm_compute;reflexivity. Qed.

Theorem large4 n : later 4 n -> RowScale.hit n 4 -> bits 26<=total 4 n.
Proof. intros L H. exact (cross4 n L (later_depth _ _ H)). Qed.
Theorem large6 : forall n, later 6 n -> RowScale.hit n 6 -> bits 72<=total 6 n.
Proof.
  apply (chain 6 19 72);[|exact cross6]. apply (high _ _ _ _ start6).
  vm_compute;split;discriminate.
Qed.
Theorem large8 : forall n, later 8 n -> RowScale.hit n 8 -> bits 101<=total 8 n.
Proof.
  apply (chain 8 18 101);[|exact cross8]. apply (high _ _ _ _ start8).
  vm_compute;split;discriminate.
Qed.
