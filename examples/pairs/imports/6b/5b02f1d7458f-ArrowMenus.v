From Stdlib Require Import ZArith List Lia.
Require Import ArrowCode ArrowAliases.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope bool_scope.

Definition fixed n qs :=
  (forall q,In q qs -> In q masks) /\
  forall i, i<n -> forall j, j<n -> i<>j ->
    exists q,In q qs /\ Nat.testbit q i <> Nat.testbit q j.

Definition tests := [2375;2405;1424;2747;31].
Definition separates i j q := negb (Bool.eqb (Nat.testbit q i) (Nat.testbit q j)).
Lemma separate i j q : separates i j q=true <-> Nat.testbit q i <> Nat.testbit q j.
Proof. unfold separates;rewrite Bool.negb_true_iff,Bool.eqb_false_iff;easy. Qed.

Lemma five : fixed 13 tests /\ length tests=5.
Proof.
  assert (U:forallb (fun q => existsb (Nat.eqb q) masks) tests=true) by (vm_compute;easy).
  assert (T:forallb (fun i => forallb (fun j =>
    (i=?j) || existsb (separates i j) tests) (seq 0 13)) (seq 0 13)=true) by (vm_compute;easy).
  split;[split|reflexivity].
  - intros q h. apply forallb_forall with (x:=q) in U;[|easy].
    apply existsb_exists in U. destruct U as [p [hp e]]. apply Nat.eqb_eq in e;subst;easy.
  - intros i hi j hj ne.
    apply forallb_forall with (x:=i) in T;[|apply in_seq;lia].
    apply forallb_forall with (x:=j) in T;[|apply in_seq;lia].
    apply Nat.eqb_neq in ne. rewrite ne in T. cbn [orb] in T.
    apply existsb_exists in T. destruct T as [q [hq e]]. exists q;split;[easy|apply separate;easy].
Qed.
Theorem compulsory qs : fixed 12 qs -> exists q,In q qs /\ In q tet.
Proof.
  intros [H U]. destruct (U 6 ltac:(lia) 10 ltac:(lia) ltac:(lia)) as [q [hq x]].
  assert (T:filter (separates 6 10) masks=tet) by (vm_compute;reflexivity).
  exists q;split;[exact hq|]. rewrite <-T. apply filter_In;split;[auto|apply separate;easy].
Qed.

(* Each row lists all the tests separating one pair. Use binary integers
   for menu entries so that comparing large mask IDs stays cheap. *)
Definition meets (qs:list Z) (rows:list (list Z)) :=
  forall r,In r rows -> exists q,In q qs /\ In q r.
Definition keep q t := negb (existsb (Z.eqb q) t).
Fixpoint possible k (rows:list (list Z)) :=
  match rows,k with
  | [],_ => true
  | _::_,O => false
  | r::rs,S j => existsb (fun q => possible j (filter (keep q) rs)) r
  end.

Lemma sound k qs rows :
  meets qs rows -> length qs<=k -> possible k rows=true.
Proof.
  revert qs rows. induction k as [|k IH];intros qs [|r rs] s b;try reflexivity.
  - destruct (s r (or_introl eq_refl)) as [q [hq _]].
    destruct qs;[easy|cbn [length] in b;lia].
  - destruct (s r (or_introl eq_refl)) as [q [hq member]].
    cbn [possible]. apply existsb_exists. exists q. split;[exact member|].
    apply IH with (qs:=remove Z.eq_dec q qs).
    + intros t ht. apply filter_In in ht. destruct ht as [a e].
      destruct (s t (or_intror a)) as [p [hp h]].
      exists p;split;[apply in_in_remove;[|easy]|easy].
      intro E;subst p. unfold keep in e.
      assert (X:existsb (Z.eqb q) t=true) by
        (apply existsb_exists;exists q;split;[easy|apply Z.eqb_refl]).
      rewrite X in e;easy.
    + pose proof (@remove_length_lt _ Z.eq_dec qs q hq);lia.
Qed.
Definition core := [(6,10);(6,8);(8,10);(8,11);(6,9);(0,6);(2,6);(4,7);(6,11);(1,9);(3,9);
   (5,9);(0,2);(1,3);(1,4);(1,5);(1,7);(3,5);(3,7);(4,5);(5,7);(3,4)].
Definition menu (p:nat*nat) := map Z.of_nat (filter (separates (fst p) (snd p)) masks).
Lemma required qs : fixed 12 qs -> meets (map Z.of_nat qs) (map menu core).
Proof.
  assert (T:forallb (fun p => (fst p <? 12) && (snd p <? 12) &&
    negb (fst p =? snd p)) core=true) by (vm_compute;easy).
  intros [a u] r h. apply in_map_iff in h. destruct h as [[i j] [<- e]].
  apply forallb_forall with (x:=(i,j)) in T;[|easy]. cbn [fst snd] in T.
  rewrite !Bool.andb_true_iff,!Nat.ltb_lt,Bool.negb_true_iff,Nat.eqb_neq in T.
  destruct T as [[i0 j0] y]. destruct (u i i0 j j0 y) as [q [hq diff]].
  exists (Z.of_nat q);split;[apply in_map;easy|]. unfold menu;apply in_map.
  apply filter_In;split;[auto|apply separate;easy].
Qed.
Theorem exhausted : possible 4 (map menu core)=false.
Proof. vm_compute;reflexivity. Qed.
Theorem minimum qs : fixed 12 qs -> 5<=length qs.
Proof.
  intro h. destruct (le_dec 5 (length qs));[easy|].
  pose proof (sound 4 _ _ (required qs h) ltac:(rewrite length_map;lia)) as E.
  rewrite exhausted in E;easy.
Qed.
