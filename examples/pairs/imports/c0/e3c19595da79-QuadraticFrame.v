(* Real input for the last three warning limits. Coefficients are in
   increasing degree. The pair holds the constant and linear remainder. *)
From Stdlib Require Import Reals ZArith List.
Import ListNotations.
Open Scope R_scope.

Definition quad := (R*R)%type.
Definition reduce2 (f:list Z) (q:quad) : R*R :=
  fold_right (fun a (t:quad) =>
     (IZR a - snd q * snd t, fst t + fst q * snd t)) (0,0) f.
Definition genuine (f:list Z) (q:quad) :=
   fst q ^ 2 < 4 * snd q /\ reduce2 f q=(0,0).
Definition profile (f:list Z) (d:nat) :=
   exists qs:list quad, length qs=d /\ NoDup (map fst qs) /\ Forall (genuine f) qs.

Definition four : list Z := [24;14;11;-2;1]%Z.
Definition six : list Z := [720;444;304;-75;55;-9;1]%Z.
Definition eight : list Z := [40320;25584;15980;-4340;3969;-1064;210;-20;1]%Z.
