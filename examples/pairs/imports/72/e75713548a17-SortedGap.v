From Stdlib Require Import List ZArith Arith Lia Bool Sorting.Mergesort Sorting.Sorted Sorting.Permutation.
Import ListNotations.
Local Open Scope Z_scope.
Module OrderZ.
  Definition t := Z.
  Definition leb := Z.leb.
  Theorem leb_total x y : leb x y=true \/ leb y x=true.
  Proof. unfold leb;rewrite !Z.leb_le;lia. Qed.
End OrderZ.
Module Arr := Mergesort.Sort OrderZ.

Definition below (x y:Z) := is_true (x<=?y).
Lemma sorted l : StronglySorted below (Arr.sort l).
Proof.
  apply Arr.StronglySorted_sort. intros x y z a b.
  unfold is_true in *;apply Z.leb_le in a,b;apply Z.leb_le;lia.
Qed.
Lemma head_le a xs y (s:StronglySorted below (a::xs)) (m:In y (a::xs)) : a<=y.
Proof.
  destruct m as [<-|m];[lia|]. apply StronglySorted_inv in s.
  pose proof (proj1 (Forall_forall _ _) (proj2 s) _ m) as h.
  exact (proj1 (Z.leb_le _ _) h).
Qed.

Fixpoint walk fuel (A B:list Z) d :=
  match fuel with
  | O => false
  | S k => match A,B with
      | [],_ => true
      | _::_,[] => true
      | x::xs,y::ys => if x<=?y then (x+d<=?y) && walk k xs B d
                        else walk k A ys d
      end end.

Lemma walked k A B d x y (a:StronglySorted below A) (b:StronglySorted below B)
    (ok:walk k A B d=true) (hx:In x A) (hy:In y B) (le:x<=y) : x+d<=y.
Proof.
  revert A B a b ok hx hy.
  induction k as [|k IH];intros [|u us] [|v vs] a b ok hx hy;try easy.
  pose proof (head_le _ _ _ a hx) as left.
  pose proof (head_le _ _ _ b hy) as right.
  cbn [walk] in ok. destruct (Z.leb_spec u v) as [cmp|cmp].
  - apply andb_true_iff in ok;destruct ok as [s H].
    destruct hx as [<-|h];[apply Z.leb_le in s;lia|].
    exact (IH _ _ (proj1 (StronglySorted_inv a)) b H h hy).
  - destruct hy as [<-|h];[lia|].
    exact (IH _ _ a (proj1 (StronglySorted_inv b)) ok hx h).
Qed.

Definition apart P d (A B:list Z) :=
  let u:=Arr.sort A in let v:=Arr.sort B in
  forallb (fun x=>x+d<=?hd 0 v+P) u &&
    walk (S (length u+length v)) u v d.
Lemma isolated P d A B x y z (pos:0<P) (check:apart P d A B=true)
    (hx:In x A) (hy:In y B) (low:0<=x) (range:0<=y<P)
    (hi:0<=z) (rel:(x+z) mod P=y) : d<=z.
Proof.
  assert (a:In x (Arr.sort A)) by (eapply Permutation_in;[apply Arr.Permuted_sort|easy]).
  assert (b:In y (Arr.sort B)) by (eapply Permutation_in;[apply Arr.Permuted_sort|easy]).
  pose proof (sorted A) as m;pose proof (sorted B) as n.
  unfold apart in check. apply andb_true_iff in check. destruct check as [W H].
  apply forallb_forall with (x:=x) in W;[|easy]. apply Z.leb_le in W.
  assert (V:hd 0 (Arr.sort B)<=y).
  { destruct (Arr.sort B) as [|w ws];[easy|]. exact (head_le _ _ _ n b). }
  destruct (Z_le_dec d z);[easy|].
  assert (e:x+z=y).
  { pose proof (Z.div_mod (x+z) P ltac:(lia)). pose proof (Z.div_pos (x+z) P ltac:(lia) pos).
    destruct (Z.eq_dec ((x+z)/P) 0);nia. }
  pose proof (walked _ _ _ _ _ _ m n H a b ltac:(lia));lia.
Qed.
