(* Fixed 17-position cut, using Room B's actual row-and-rank model.
   Occurrences are separate replies, even at a repeated address. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
Require Import CutMenus.
Import ListNotations.

Fixpoint bill (p:nat->nat) (xs:list nat) :=
  match xs with []=>0 | x::s=>p x + bill p s end.
Definition on (x y:nat) := if x=?y then 1 else 0.
Definition qty x xs := bill (on x) xs.
Definition weight i b j c n := if Bool.eqb (ask i b n) (ask j c n) then 0 else 1.
Definition separates d xs := forall i b j c, i<>j -> b<48 -> c<48 ->
    d<=bill (weight i b j c) xs.
Definition wins := separates 4.

Lemma add p xs ys : bill p (xs++ys)=bill p xs+bill p ys.
Proof. induction xs;cbn [bill app];lia. Qed.
Lemma rearrange p xs ys : Permutation xs ys -> bill p xs=bill p ys.
Proof. intro h. induction h;cbn [bill] in *;lia. Qed.
Lemma count x xs : count_occ Nat.eq_dec xs x=qty x xs.
Proof.
  unfold qty. induction xs as [|y s h];[reflexivity|].
  cbn [count_occ bill]. unfold on in *. destruct (Nat.eq_dec y x), (Nat.eqb_spec x y);lia.
Qed.
Lemma same_bills xs ys : (forall p,bill p xs=bill p ys) -> Permutation xs ys.
Proof. intro e. apply (proj2 (Permutation_count_occ Nat.eq_dec xs ys)).
  intro x. rewrite !count. apply e.
Qed.
Lemma exchange g xs ys : Permutation xs ys -> separates g xs -> separates g ys.
Proof. intros h u i b j c d s t. rewrite <-(rearrange _ _ _ h). now apply u. Qed.
(* Fourteen free positions in each of four open intervals. *)

Definition loX x := ((2<=?x)&&(x<?16) || (18<=?x)&&(x<?32))%bool.
Definition hiX x := ((34<=?x)&&(x<?48) || (50<=?x)&&(x<?64))%bool.
Definition spare x := (loX x || hiX x)%bool.
Definition flag (f:nat->bool) x := if f x then 1 else 0.
Definition L := flag loX.
Definition H := flag hiX.
Definition used x := on 1 x+on 16 x+on 49 x+on 64 x+on 32 x+on 33 x+
   on 48 x+on 17 x+L x+H x.

Lemma cost_filter p f xs : bill (fun x=>flag f x*p x) xs=bill p (filter f xs).
Proof. induction xs as [|x s h];[reflexivity|]. cbn [bill filter flag] in *.
  unfold flag in *. destruct (f x);cbn [bill];lia.
Qed.
Lemma length_filter f xs : bill (flag f) xs=length (filter f xs).
Proof. induction xs as [|x s h];[reflexivity|]. cbn [bill filter flag] in *.
  unfold flag in *. destruct (f x);cbn [length];lia.
Qed.
Lemma weight_zero i b j c x : 65<x -> weight i b j c x=0.
Proof.
  intro h. unfold weight,ask. rewrite (proj2 (Nat.leb_gt x 65) h). reflexivity.
Qed.
Lemma bounded x : used x<=1.
Proof.
  destruct (le_dec x 65) as [a|a].
  - assert (h:forallb (fun i=>used i<=?1) (seq 0 66)=true) by (vm_compute;reflexivity).
    apply Nat.leb_le, (proj1 (forallb_forall _ _) h). apply in_seq;lia.
  - unfold used,L,H,flag,loX,hiX,on.
    repeat match goal with
    | |-context[?v=?x] => rewrite (proj2 (Nat.eqb_neq v x) ltac:(lia))
    | |-context[x<? ?v] => rewrite (proj2 (Nat.ltb_ge x v) ltac:(lia))
    end. rewrite !Bool.andb_false_r. cbn. lia.
Qed.
Lemma budget xs : bill used xs<=length xs.
Proof. induction xs as [|x t h];cbn [length bill];[lia|pose proof (bounded x);lia]. Qed.

Definition Cert i b j c (f:nat->nat) :=
  forallb (fun x=>weight i b j c x<=?f x) (seq 0 66).
Lemma pay xs i b j c f : wins xs -> i<>j -> b<48 -> c<48 ->
  Cert i b j c f = true -> 4<=bill f xs.
Proof.
  intros ok e s t h. apply (Nat.le_trans _ _ _ (ok i b j c e s t)).
  clear ok. induction xs as [|x us a];cbn [bill];[lia|].
  apply Nat.add_le_mono;[|assumption].
  destruct (le_dec x 65).
  - apply Nat.leb_le,(proj1 (forallb_forall _ _) h). apply in_seq;lia.
  - rewrite weight_zero by lia. lia.
Qed.
