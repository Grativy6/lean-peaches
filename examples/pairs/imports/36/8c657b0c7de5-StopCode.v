(* Room A. Smallest interval label reserved for any row past the end.
   The actual overshoot remains observable as SafeWalk.bounded. *)
From Stdlib Require Import Arith PeanoNat Lia.
Require Import SafeWalk BinaryRows.

Definition code k u z t := Nat.min (S z) (bounded k u z t).
Definition update k z x :=
  if Nat.leb x z then Nat.min (S z) (jump k x) else S z.
Definition flat k u z t := code k u z t=code k u z (S t).
Definition stops k u z t := flat k u z t /\ forall i,i<t -> ~flat k u z i.
Lemma next k u z t : code k u z (S t)=update k z (code k u z t).
Proof.
  unfold code,update. cbn [bounded]. destruct (Nat.leb_spec (bounded k u z t) z) as [l|l].
  - rewrite (Nat.min_r (S z) (bounded k u z t)) by lia.
    rewrite (proj2 (Nat.leb_le _ _) l). reflexivity.
  - rewrite Nat.min_l by lia. rewrite (proj2 (Nat.leb_gt (S z) z) ltac:(lia)). reflexivity.
Qed.
Lemma stays k u z t : flat k u z t -> flat k u z (S t).
Proof.
  intro H. unfold flat in *. rewrite (next _ _ _ (S t)),<-H. rewrite <-next. exact H.
Qed.
Lemma cap k u z t (P:0<k) : code k u z t=Nat.min (S z) (walk k u t).
Proof. unfold code. pose proof (bounded_spec _ u z t P). lia. Qed.
Theorem order k u v z t (P:0<k) (A:u<=v<=jump k u) :
  code k u z t<=code k v z t<=code k u z (S t).
Proof. rewrite !cap by exact P. pose proof (between _ _ _ t P A). lia. Qed.

Theorem done k u z (P:0<k) (L:k<u) : flat k u z (budget k u z).
Proof.
  unfold flat,code. cbn [bounded]. fold (answer k u z).
  destruct (Nat.leb_spec (answer k u z) z) as [l|l];[|reflexivity].
  destruct (proj2 (answer_spec _ _ z P L) l) as [A [H _]].
  rewrite (proj2 (fixed k (answer k u z) P ltac:(lia)) H). reflexivity.
Qed.
Theorem difference k u v z t r (P:0<k) (A:u<=v<=jump k u)
    (U:stops k u z t) (V:stops k v z r) : r<=t<=S r.
Proof.
  destruct U as [X I],V as [Y J].
  pose proof (stays _ _ _ _ X) as E.
  split.
  - destruct (le_dec r t);[assumption|exfalso]. apply (J t ltac:(lia)).
    pose proof (order _ _ _ z t P A). pose proof (order _ _ _ z (S t) P A).
    unfold flat in *. lia.
  - destruct (le_dec t (S r));[assumption|exfalso]. apply (I (S r) ltac:(lia)).
    pose proof (order _ _ _ z r P A). pose proof (order _ _ _ z (S r) P A).
    pose proof (order _ _ _ z (S (S r)) P A). pose proof (stays _ _ _ _ Y).
    unfold flat in *. lia.
Qed.
