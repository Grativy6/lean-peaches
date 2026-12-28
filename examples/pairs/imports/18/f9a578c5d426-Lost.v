(* If the receiver also loses k, the sender must distinguish three
   same-depth pairs of allowances. This criterion is exact. *)
From Stdlib Require Import Arith List Lia Bool PeanoNat.
Require Import SignalTable ExchangeRule Hint.
Import ListNotations.

Lemma needed h m : may hidden h m -> plain h /\ 3<=m.
Proof.
  intros [f [B T]].
  pose proof (need _ _ 11 1 14 1 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as C.
  pose proof (need _ _ 27 1 29 1 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as D.
  pose proof (need _ _ 91 0 123 0 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as E.
  pose proof (need _ _ 14 10 14 11 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as A.
  pose proof (need _ _ 14 10 91 1 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as X.
  pose proof (need _ _ 14 11 91 1 T ltac:(unfold wires;cbn [In];intuition) eq_refl) as Y.
  unfold use in *. split.
  - unfold plain;repeat split;congruence.
  - exact (triangle3 _ _ _ _ (B _ _) (B _ _) (B _ _) A Y X).
Qed.
Definition form s u v := layout true s (negb s) u v (negb v).
Lemma normal h : plain h ->
   shape h=form (whereAt h 27) (whereAt h 46) (whereAt h 91).
Proof.
  intros [A [B C]]. unfold shape,form,whereAt.
  assert (first: xorb (h 14) (h 11)=true) by (destruct (h 14),(h 11);easy).
  assert (next: xorb (h 29) (h 11)=negb (xorb (h 27) (h 11))) by
    (destruct (h 29),(h 27),(h 11);easy).
  assert (last: xorb (h 123) (h 11)=negb (xorb (h 91) (h 11))) by
    (destruct (h 91),(h 123),(h 11);easy).
  rewrite first,next,last;easy.
Qed.

Definition chart (u v c:bool) : list nat :=
 match u,v,c with
 | false,false,false => [1;0;0;0;0;1;1;0;0;1;2;0;1;0]
 | false,false,true => [0;1;0;0;0;1;1;0;0;1;1;2;2;1]
 | false,true,false => [1;1;0;0;0;1;1;0;0;1;2;0;1;0]
 | false,true,true => [0;0;0;0;0;1;1;0;0;1;1;2;2;0]
 | true,false,false => [0;0;0;0;0;1;1;0;0;1;0;1;0;1]
 | true,false,true => [1;1;0;0;0;1;1;0;1;0;2;1;0;2]
 | true,true,false => [0;1;0;0;0;1;1;0;0;1;0;1;0;1]
 | true,true,true => [1;0;0;0;0;1;1;0;1;0;2;1;1;2]
 end.
Definition label u v c i := (nth i (chart u v c) 0) mod 3.
Definition table u v : Tag :=
 fun c b=>label u v c (if b<?12 then b else 12+b mod 2).
Lemma safe s u v : answers hidden (use (form s u v) (table u v)).
Proof.
  apply good.
  - destruct s,u,v;vm_compute;reflexivity.
  - intros b L _.
    change (table u v true b<>table u v u 1).
    unfold table. destruct (Nat.ltb_spec b 12);[lia|].
    pose proof (Nat.mod_upper_bound b 2 ltac:(lia)).
    destruct (b mod 2) as [|[|i]];try lia;destruct u,v;vm_compute;discriminate.
Qed.
Theorem hidden_exact h m : may hidden h m <-> plain h /\ 3<=m.
Proof.
  split;[apply needed|]. intros [A B]. apply pull. rewrite (normal h A).
  exists (table (whereAt h 46) (whereAt h 91)). split.
  - intros c b. unfold table,label. apply Nat.lt_le_trans with (m:=3);[apply Nat.mod_upper_bound;lia|easy].
  - apply safe.
Qed.
