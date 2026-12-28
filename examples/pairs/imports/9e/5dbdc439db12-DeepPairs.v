(* Proposed by survey.py. The proof checks the two ordinary counts,
   different low bytes, and the covering problem on every pair. *)
From Stdlib Require Import Arith List ZArith Bool PeanoNat Lia.
Require Import Panels20 OuterBits.
Open Scope Z_scope.
Import ListNotations.
Definition six : list Edge := [
  (82,905);
  (18,867);
  (16,169);
  (196,788);
  (210,15);
  (18,978);
  (18,914)].
Definition sixteen : list Edge := [
  (426002,262158);
  (5266,116835);
  (37897,262185);
  (229394,116835);
  (487432,824329);
  (112647,487432);
  (41,524303);
  (262163,802827);
  (17,466954);
  (20,917545);
  (991242,524303);
  (18,37897);
  (378979,950284);
  (578566,262158);
  (112647,466954);
  (38034,41);
  (1021074,393229);
  (20,425996);
  (116835,786452);
  (365714,466954);
  (38034,524303);
  (524305,487432);
  (16,393257);
  (18,824466);
  (116835,262163);
  (116835,131113);
  (378979,578566);
  (578566,950284);
  (17,802827);
  (360466,425996);
  (18,262185);
  (16,524308);
  (262162,524303);
  (300041,425996);
  (261316,786452);
  (261316,131113);
  (472581,393229);
  (466954,802827);
  (641123,393229);
  (19,523460);
  (16,791698)].
Lemma first_test : challenge 6 6 six=true.
Proof. vm_compute;reflexivity. Qed.
Lemma last_test : challenge 16 5 sixteen=true.
Proof. vm_compute;reflexivity. Qed.
Theorem low d N b : (d<=6)%nat -> sufficient d N b -> (7<=b)%nat.
Proof. exact (fails 6 6 six ltac:(lia) first_test d N b). Qed.
Theorem intermediate d N b : (d<=16)%nat -> sufficient d N b -> (6<=b)%nat.
Proof. exact (fails 16 5 sixteen ltac:(lia) last_test d N b). Qed.
