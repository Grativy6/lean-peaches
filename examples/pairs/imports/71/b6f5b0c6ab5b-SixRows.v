(* Compare every compatible count to the first integer above the target.
   The named row must both attain this bound and cross the next high bit. *)
From Stdlib Require Import ZArith Lia Bool.
Require Import CheckPascal PolynomialRows SplitRows PanelFacts NearLists.
Open Scope Z_scope.

Definition a91 := 469474466890223939387744405324262585142035413424758723.
Definition a92 := 469474466892517312802037171625325127368965683314425877.
Definition a93 := 469474466892517312802037171625325127368965683314425877.
Definition a94 := 469474466901194312604572475038386463102698066274680847.
Definition a95 := 469474466909464713172438681525030864079521726478598154.
Definition a96 := 469474466917675401959604707900876287099576622532298760.

Definition compare_row (d:nat) a (h:nat) :=
  let y:=poly 24 a in
  (24 <? a) && (bill top <? y) &&
  ((y-bill top) mod bill (bits d*oddPart) =? 0) &&
  (y <? bill (top+bits (4200-h))) &&
  (bill (top+bits (4200-S h)) <=? y).
Definition data d a h := compare_row d a h && delayed d a.

Lemma data91 : data 91 a91 37=true.
Proof. vm_compute;reflexivity. Qed.
Lemma data92 : data 92 a92 32=true.
Proof. vm_compute;reflexivity. Qed.
Lemma data93 : data 93 a93 32=true.
Proof. vm_compute;reflexivity. Qed.
Lemma data94 : data 94 a94 30=true.
Proof. vm_compute;reflexivity. Qed.
Lemma data95 : data 95 a95 29=true.
Proof. vm_compute;reflexivity. Qed.
Lemma data96 : data 96 a96 29=true.
Proof. vm_compute;reflexivity. Qed.
