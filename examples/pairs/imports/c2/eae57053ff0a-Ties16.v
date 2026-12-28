From Stdlib Require Import Arith List Bool Lia Permutation.
Require Import Covers16 Pieces16 Good16 All16 Rates16 Cheap16.
Import ListNotations.
Open Scope bool_scope.

Definition tied p v := 4*bill p b4=v /\ 4*bill p c4=v.
Definition first p v :=
  if 4*bill p a4=?v then a4 else if 4*bill p b4=?v then b4 else c4.

Lemma unequal p : distinct p -> bill p a4<>bill p b4 /\ bill p a4<>bill p c4.
Proof.
  intros [_ H]. specialize (H 64 33 ltac:(lia) ltac:(lia)) as f.
  specialize (H 1 32 ltac:(lia) ltac:(lia)) as g. cbn [a4 b4 c4 bill]. lia.
Qed.
Lemma spare_info x : In x outposts -> x<=65 /\ x<>32 /\ x<>33.
Proof.
  intro m. apply outpost in m. unfold spare,loX,hiX in m.
  rewrite !Bool.orb_true_iff,!Bool.andb_true_iff,!Nat.ltb_lt,!Nat.leb_le in m. lia.
Qed.

Lemma clash p v x : distinct p -> tied p v -> In x outposts ->
   2*bill p (eight x)<>v.
Proof.
  intros [_ h] [u z] m. destruct (spare_info _ m) as [l [s t]].
  pose proof (h x 32 l ltac:(lia)). pose proof (h x 33 l ltac:(lia)).
  unfold eight,tip. rewrite add. cbn [b4 c4 base8 bill] in *. destruct (x<?32);lia.
Qed.

Lemma single_four p v : distinct p -> ~tied p v ->
  (4*bill p a4=v -> a4=first p v) /\
  (4*bill p b4=v -> b4=first p v) /\
  (4*bill p c4=v -> c4=first p v).
Proof.
  intros h nt. pose proof (unequal _ h). unfold tied in nt.
  unfold first. destruct (Nat.eqb_spec (4*bill p a4) v),
    (Nat.eqb_spec (4*bill p b4) v);intuition lia.
Qed.

Definition choose p v z := hd 0 (filter
  (fun x=>(tip x=?z) && (2*bill p (eight x)=?v)) outposts).
Lemma first_in {A:Type} (xs:list A) a b : In b xs -> In (hd a xs) xs.
Proof. destruct xs;[contradiction|intros;now left]. Qed.
Lemma same_price p x y : distinct p -> In x outposts -> In y outposts -> tip x=tip y ->
    2*bill p (eight x)=2*bill p (eight y) -> x=y.
Proof.
  intros [_ h] u v eq. apply spare_info in u,v.
  unfold eight. rewrite !add,eq. cbn [bill]. intro e. apply h;lia.
Qed.

Lemma one_tip p v x z : distinct p -> In x outposts -> 2*bill p (eight x)=v ->
    tip x=z -> x=choose p v z.
Proof.
  intros h m e <-. unfold choose.
  set (f:=fun y=>(tip y=?tip x) && (2*bill p (eight y)=?v)).
  assert (a:In x (filter f outposts)).
  { apply filter_In. split;[assumption|]. unfold f. now rewrite e,!Nat.eqb_refl. }
  pose proof (first_in _ 0 _ a) as b. apply filter_In in b. destruct b as [u t].
  change ((tip (hd 0 (filter f outposts))=?tip x) &&
     (2*bill p (eight (hd 0 (filter f outposts)))=?v)=true) in t.
  rewrite Bool.andb_true_iff,!Nat.eqb_eq in t. apply (same_price p _ _ h m u);lia.
Qed.

Lemma two_choices p v x : distinct p -> In x outposts -> 2*bill p (eight x)=v ->
   x=choose p v 32 \/ x=choose p v 33.
Proof.
  intros h m a. destruct (x<?32) eqn:e;[left|right];apply one_tip;try assumption;
    unfold tip;now rewrite e.
Qed.
