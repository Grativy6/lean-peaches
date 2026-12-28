(* Each list ends at the first constant tail. The audit proves the
   entire future and every count in the finite prefix. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import PolynomialRows OrbitCounts PlanTree14 PlanTree27 PlanTree29 PlanTree46 PlanTree91 PlanTree123.
Import ListNotations.
Open Scope Z_scope.

Definition line14 : list Z := [8;14;24;32;44;52;76;76;92;92;124;124;60].
Lemma all14 : model 14 12 line14.
Proof.
  apply (certify 14 11 3 _ _ _ checked14).
  - vm_compute;reflexivity.
  - exists ((fact 14/bits 11)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Definition line27 : list Z := [16;30;52;84;116;180;260;388;420;548;868;1252;1764;1764;2788;2788;4836;8932].
Lemma all27 : model 27 17 line27.
Proof.
  apply (certify 27 23 4 _ _ _ checked27).
  - vm_compute;reflexivity.
  - exists ((fact 27/bits 23)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Definition line29 : list Z := [16;30;56;96;140;188;228;260;340;340;372;372;436;436;564;564;820;820;1332;1332;308].
Lemma all29 : model 29 20 line29.
Proof.
  apply (certify 29 25 4 _ _ _ checked29).
  - vm_compute;reflexivity.
  - exists ((fact 29/bits 25)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Definition line46 : list Z := [32;60;108;176;272;376;488;648;776;968;1096;968;1224].
Lemma all46 : model 46 12 line46.
Proof.
  apply (certify 46 42 5 _ _ _ checked46).
  - vm_compute;reflexivity.
  - exists ((fact 46/bits 42)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Definition line91 : list Z := [64;124;228;400;656;1040;1488;2256;2896;4176;5456;6992;9040;15184;23376;23376;31568;47952].
Lemma all91 : model 91 17 line91.
Proof.
  apply (certify 91 86 6 _ _ _ checked91).
  - vm_compute;reflexivity.
  - exists ((fact 91/bits 86)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.

Definition line123 : list Z := [64;126;244;468;852;1380;1956;2980;4132;6180;7460;9508;13092;21284;29476;37668;45860;62244].
Lemma all123 : model 123 17 line123.
Proof.
  apply (certify 123 117 6 _ _ _ checked123).
  - vm_compute;reflexivity.
  - exists ((fact 123/bits 117)/2). vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
