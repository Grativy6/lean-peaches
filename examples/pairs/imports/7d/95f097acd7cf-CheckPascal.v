(* A small, separate checker for the expensive part of the #008 certificates.
   Keep k! times the binomial partial sum, and the last falling product,
   with only the low bits requested. PolynomialRows proves the specification. *)
From Stdlib Require Import List ZArith.
Open Scope Z_scope.

Fixpoint sweep (mask x:Z) (k:nat) : Z * Z :=
  match k with
  | O => (1,1)
  | S i =>
    let '(a,b) := sweep mask x i in
    let y := Z.land (a*(x-Z.of_nat i)) mask in
    (y,Z.land (b*Z.of_nat (S i)+y) mask)
  end.

Definition test (k w:nat) (xs:list Z) : bool :=
  let mask := Z.ones (Z.of_nat (2*k+w)) in
  forallb (fun x => snd (sweep mask x k) =? 0) xs.
