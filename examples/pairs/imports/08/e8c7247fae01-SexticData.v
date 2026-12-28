(* A second integer-valued polynomial reverses each of the fifteen
   transformations in the sextic source. These are coefficient equalities. *)
From Stdlib Require Import ZArith List Bool Lia.
Require Import LiftBits WordRows LocalSamples MoveSamples LiftRoots Denominators IntegerForms
  Canonical53 Partners ClearFactors Generators53 Decode53 LocalExclusion AtLimits
  TwoVariables Return6.
Import ListNotations.
Open Scope Z_scope.

Definition first6 t : book := snd (patch t).
Definition other6 t : book := nth t return6 [].
Definition term6 t := 26+4*nth 5 (fst (patch t)) 0.
Definition lin6 t : pol := [Z.of_nat t;15].
Definition front t :=
   map (times (45^4)) (mulB (clear3 (first6 t)) (clear3 (other6 t))).
Definition reverse6 t :=
   map (times (9*2^term6 t)) (plain (powp (substP lo6 (lin6 t)) 4)).
Definition check6 t :=
   (0<=?term6 t) && Nat.eqb (length (first6 t)) 5 && sameB lo6 (front t) (reverse6 t).

Lemma bases : each 8 (fun j=>ClearFactors.test lo6 (nth j fixed6 []) (nth j partner6 [])
   (nth j exponent6 0) 1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma partners : each 15 check6=true.
Proof. vm_compute;reflexivity. Qed.
