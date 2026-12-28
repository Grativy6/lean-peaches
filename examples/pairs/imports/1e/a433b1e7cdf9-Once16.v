(* Give each unordered interview one place in the count. Equality of
   multisets implies equality of the key. We need only this direction. *)
From Stdlib Require Import List Arith Lia NArith Permutation FSets.FMapPositive.
Require Import Covers16.
Import ListNotations.

Definition addressFee n := N.shiftl 1 (N.of_nat (5*n)).
Fixpoint tag (xs:list nat) : N :=
  match xs with []=>0%N | x::s => (addressFee x+tag s)%N end.
Definition key xs := N.succ_pos (tag xs).
Lemma tag_perm xs ys : Permutation xs ys -> tag xs=tag ys.
Proof. intro h. induction h;cbn [tag];congruence || lia. Qed.
Lemma key_perm xs ys : Permutation xs ys -> key xs=key ys.
Proof. intro h. unfold key. now rewrite (tag_perm _ _ h). Qed.

Fixpoint fresh (keys:list positive) (seen:PositiveMap.t unit) :=
  match keys with
  | [] => true
  | k::s => match PositiveMap.find k seen with
    | Some _ => false
    | None => fresh s (PositiveMap.add k tt seen)
    end
  end.
Definition unique (xs:list (list nat)) := fresh (map key xs) (PositiveMap.empty unit).
Lemma fresh_sound keys : forall seen,fresh keys seen=true ->
   NoDup keys /\ forall k,In k keys -> PositiveMap.find k seen=None.
Proof.
  induction keys as [|x s ih]; intros seen h.
  - split;[constructor|contradiction].
  - cbn [fresh] in h. destruct (PositiveMap.find x seen) eqn:E;[discriminate|].
    destruct (ih _ h) as [n a]. split.
    + constructor;[|assumption]. intro m. specialize (a x m). rewrite PositiveMap.gss in a. discriminate.
    + intros k [<-|m];[exact E|]. specialize (a k m).
      destruct (Pos.eq_dec k x) as [->|ne];[exact E|]. now rewrite PositiveMap.gso in a.
Qed.

Fixpoint apart (xs:list (list nat)) : Prop :=
  match xs with
  | []=>True
  | x::s=>(forall y,In y s -> ~Permutation x y) /\ apart s
  end.

Lemma once xs : unique xs=true -> apart xs.
Proof.
  intro h. pose proof (proj1 (fresh_sound _ _ h)) as e. clear h.
  induction xs as [|x s ih];[exact I|]. cbn [map] in e.
  inversion e as [|? ? no nd];subst. split;[|exact (ih nd)].
  intros y m p. apply no. rewrite (key_perm _ _ p). now apply in_map.
Qed.

Definition represents (P:list nat->Prop) (rs:list (list nat)) :=
    forall xs,P xs <-> exists ys,In ys rs /\ Permutation xs ys.
Definition exactCount (P:list nat->Prop) n :=
    exists rs,represents P rs /\ apart rs /\ length rs=n.
