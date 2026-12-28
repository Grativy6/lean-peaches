(* Work with evaluations at ordinary integers, not a splitting field.
   Sample points may be replaced by any lifts with the indicated residues. *)
From Stdlib Require Import Arith ZArith List Bool Lia.
Require Import LiftBits WordRows Reconstruction Readings53 Generators53 Decode53 TagChecks.
Import ListNotations.
Open Scope Z_scope.

Definition val (p:list Z) x := fold_right (fun a b=>a+x*b) 0 p.
Definition point (xs:list Z) i := nth i xs 0.
Definition f4 x := x^4-2*x^3+11*x^2+14*x+24.
Definition f6 x := x^6-9*x^5+55*x^4-75*x^3+304*x^2+444*x+720.
Definition f8 x := x^8-20*x^7+210*x^6-1064*x^5+3969*x^4-4340*x^3+15980*x^2+25584*x+40320.
Definition slope4 x z := x^3+x^2*z+x*z^2+z^3-2*(x^2+x*z+z^2)+11*(x+z)+14.
Definition factor4 x a z := f4 a/3+(x-a)/3*slope4 a z.
Definition fixed4 j z := match j with
  | O => factor4 (-1) 2 z
  | 1%nat => factor4 3 0 z
  | 2%nat => factor4 4 1 z
  | 3%nat => factor4 9 0 z
  | _ => 2
  end.
Definition column4 n t z : vec := fun j=>
  if Nat.eqb j 4 then factor4 n (Z.of_nat t) z else fixed4 j z.
Definition lift4 i t := point seed4 i+2^28*((Z.of_nat t-point seed4 i) mod 3).

Definition patch t := nth t patch6 ([],[]).
Definition block t j := nth j (snd (patch t)) [].
Definition delta u := (u^3-u)/3.
Definition final6 t u z :=
  val (block t 0) z+u*val (block t 1) z+u^2*val (block t 2) z+
  delta u * val (block t 3) z+u^4*val (block t 4) z.
Definition column6 t u z : vec := fun j=>
  if Nat.eqb j 8 then final6 t u z else val (nth j fixed6 []) z.
Definition lift6 i t := (point seed6 i-Z.of_nat t)*4407542050678335532783.

Definition first8 (l:list (list Z * list Z * Z)) j := fst (fst (nth j l ([],[],0))).
Definition part8 j := first8 corr8 j.
Definition value8 j := first8 fixed8 j.
Definition adjust8 i k := (point seed8 i - point seed8 (skip i k))*19252191972989998275429295665139.
Definition last8 a b c d z :=
   d * val (part8 a) z * val (part8 (9+b)%nat) z * val (part8 (14+c)%nat) z.
Definition column8 a b c d z : vec := fun j=>
  if Nat.ltb j 11 then val (value8 j) z else last8 a b c d z.

Lemma samples4 : each 4 (fun i=>each 3 (fun t=>each 3 (fun k=>each 6 (fun j=>
   test_tag 28 11 (column4 (lift4 i t) t (point seed4 (skip i k)) j) (read4 i t k j)))))=true.
Proof. vm_compute. reflexivity. Qed.

Lemma constant6 : each 8 (fun j=>each 6 (fun i=>
   test_tag 72 11 (val (nth j fixed6 []) (point seed6 i)) (fix_at fixedRead6 j i)))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma moving6 : each 6 (fun i=>each 15 (fun t=>each 5 (fun k=>
   test_tag 72 11 (final6 t (lift6 i t) (point seed6 (skip i k))) (move_at movingRead6 i t k))))=true.
Proof. vm_compute. reflexivity. Qed.

Lemma constant8 : each 11 (fun j=>each 8 (fun i=>
   test_tag 104 20 (val (value8 j) (point seed8 i)) (fix_at fixRead8 j i)))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma patches8 : each 21 (fun j=>each 8 (fun i=>
   test_tag 104 20 (val (part8 j) (point seed8 i)) (fix_at corrRead8 j i)))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma moving8 : each 8 (fun i=>each 7 (fun k=>
   test_tag 104 20 (adjust8 i k) (fix_at baseRead8 i k)))=true.
Proof. vm_compute. reflexivity. Qed.
