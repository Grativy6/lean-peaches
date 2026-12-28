(* Count by terminal addresses. One early index is removed if present and
   the reserved moving word is then included, regardless of its location. *)
From Stdlib Require Import ZArith.
Require Import PolynomialRows MixedTail ScaledRows.
Open Scope bool_scope.
Open Scope Z_scope.

Inductive tree : Type :=
| finish (l:leaf)
| fork (left right:tree).

Definition bill n a d l :=
  (n-a)/bits d + 1 - digit (a<=?Z.of_nat (cutoff l)) + digit (moving l).
Fixpoint checkTree n a d t :=
  match t with
  | finish l=>pass n a d l
  | fork p q=>checkTree n a (S d) p && checkTree n (a+bits d) (S d) q
  end.
Fixpoint total n a d t :=
  match t with
  | finish l=>bill n a d l
  | fork p q=>total n a (S d) p + total n (a+bits d) (S d) q
  end.
