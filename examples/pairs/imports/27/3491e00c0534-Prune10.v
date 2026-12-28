(* Search for a necessary condition. The two groups of opposite phases
   each use only seven of the decimal digits. Rocq compares the
   explicit lists of possible replies directly. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.
Open Scope bool_scope.

Definition reports q h := map (fun x=>(h+x) mod q).
Definition disjoint (xs ys:list nat) :=
  forallb (fun x=>negb (existsb (Nat.eqb x) ys)) xs.
Definition pair q xs i j := disjoint (reports q i xs) (reports q j xs).
Definition triple q xs i j k :=
  let a:=reports q i xs in let b:=reports q j xs in let c:=reports q k xs in
  if disjoint a b then if disjoint a c then disjoint b c else false else false.
Definition stepR q a c r := pair q [0;a;c;r] c (a+r).
Definition stepS q a c r s :=
  let xs:=[0;a;c;r;s] in if pair q xs c (a+r) then pair q xs a (c+s) else false.
Definition stepB q a c r s b :=
  let xs:=[0;a;c;r;s;b] in if triple q xs c (a+r) (b+s) then pair q xs a (c+s) else false.
Definition stepD q a c r s b d :=
  let xs:=[0;a;c;r;s;b;d] in
    if triple q xs c (a+r) (b+s) then triple q xs a (c+s) (d+r) else false.

Definition finalStep q a b c d u v :=
  if q<?19 then triple q [0;b;d;u;v;c;a] d (b+u) (c+v)
  else if stepS q b d u v then stepD q b d u v c a else false.

Definition otherPair q a b c d :=
  let l:=seq 0 q in existsb (fun u=>
    if stepR q b d u then existsb (fun v=>
      finalStep q a b c d u v) l else false) l.

Definition attempt q a :=
  let l:=seq 0 q in existsb (fun c=>existsb (fun r=>
    if stepR q a c r then existsb (fun s=>
      if stepS q a c r s then existsb (fun b=>
        if stepB q a c r s b then existsb (fun d=>
          if stepD q a c r s b d then otherPair q a b c d else false) l
        else false) l else false) l else false) l) l.

Definition pivots q := filter (fun a=>q mod a=?0) (seq 0 q).
Definition passed q := existsb (attempt q) (pivots q).
Definition apart q xs i j := forall x,In x xs -> forall y,In y xs ->
    (i+x) mod q<>(j+y) mod q.

Lemma pair_ok q xs i j : apart q xs i j -> pair q xs i j=true.
Proof.
  intro h. apply forallb_forall. intros u p. apply in_map_iff in p. destruct p as [x [<- a]].
  apply Bool.negb_true_iff, Bool.not_true_iff_false. intro bad.
  apply existsb_exists in bad. destruct bad as [z [m eq]]. apply in_map_iff in m.
  destruct m as [y [<- b]]. apply Nat.eqb_eq in eq. exact (h x a y b eq).
Qed.
Definition trio q xs i j k := apart q xs i j /\ apart q xs i k /\ apart q xs j k.
Lemma triple_ok q xs i j k : trio q xs i j k -> triple q xs i j k=true.
Proof.
  intros [a [b c]]. unfold triple.
  change ((if pair q xs i j then if pair q xs i k then pair q xs j k else false else false)=true).
  now rewrite (pair_ok _ _ _ _ a),(pair_ok _ _ _ _ b),(pair_ok _ _ _ _ c).
Qed.
