From Stdlib Require Import ZArith List Lia.
Require Import PolynomialRows FourTests.
Open Scope Z_scope.
Import ListNotations.

Definition top := 2^4200.
Definition bill z := fact 24 * z.

Definition r131071 : list Z := [1;18].
Definition u131071 : list Z := [63774;108423;5446;124654;51102;2683;114407;113487;54233;57187;28004;104081;79943;129364;59919;23414;75449;39448;39090;97467;37629;35256;0;0].

Lemma list131071 x : (131071 | poly 24 x - bill top) -> onList 131071 r131071 x.
Proof.
  intro H.
  apply (listed _ (bill 2) _ _ u131071).
  - apply (small_prime 362);vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - replace (poly 24 x-bill 2) with ((poly 24 x-bill top)+(bill top-bill 2)) by ring.
    apply Z.divide_add_r;[assumption|].
    apply Z.mod_divide;[discriminate|vm_compute;reflexivity].
Qed.

Definition r524287 : list Z := [1;20].
Definition u524287 : list Z := [311983;500087;362350;372571;244422;392295;377475;517904;420357;113280;479302;517972;247;359626;138943;343764;481904;454564;126014;228707;43568;351966;0;0].

Lemma list524287 x : (524287 | poly 24 x - bill top) -> onList 524287 r524287 x.
Proof.
  intro H.
  apply (listed _ (bill 2) _ _ u524287).
  - apply (small_prime 724);vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - replace (poly 24 x-bill 2) with ((poly 24 x-bill top)+(bill top-bill 2)) by ring.
    apply Z.divide_add_r;[assumption|].
    apply Z.mod_divide;[discriminate|vm_compute;reflexivity].
Qed.

Definition r8191 : list Z := [1;14;547;3110;3951;7786].
Definition u8191 : list Z := [3194;5832;2844;1833;2379;1830;7557;3499;5882;7589;1643;7880;4105;5369;3055;7036;3597;121;0;0;0;0;0;0].

Lemma list8191 x : (8191 | poly 24 x - bill top) -> onList 8191 r8191 x.
Proof.
  intro H.
  apply (listed _ (bill 2) _ _ u8191).
  - apply (small_prime 90);vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - replace (poly 24 x-bill 2) with ((poly 24 x-bill top)+(bill top-bill 2)) by ring.
    apply Z.divide_add_r;[assumption|].
    apply Z.mod_divide;[discriminate|vm_compute;reflexivity].
Qed.

Definition r29 : list Z := [0;28].
Definition u29 : list Z := [5;19;3;15;27;16;21;16;9;0;9;6;8;2;0;8;18;19;19;5;1;18;0;0].

Lemma list29 x : (29 | poly 24 x - bill top) -> onList 29 r29 x.
Proof.
  intro H.
  apply (listed _ (bill 1) _ _ u29).
  - apply (small_prime 5);vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - replace (poly 24 x-bill 1) with ((poly 24 x-bill top)+(bill top-bill 1)) by ring.
    apply Z.divide_add_r;[assumption|].
    apply Z.mod_divide;[discriminate|vm_compute;reflexivity].
Qed.
