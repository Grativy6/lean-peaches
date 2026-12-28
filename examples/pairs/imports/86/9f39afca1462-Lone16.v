From Stdlib Require Import Arith List Permutation Lia.
Require Import Covers16 Pieces16 Good16 All16 Once16 Rates16 Cheap16.
Import ListNotations.

Definition possible xs := exists p,distinct p /\ lone p xs.
Definition sameKey xs := exists ys,In ys pure /\ Permutation xs ys.

Lemma attained p xs : lone p xs -> sameKey xs.
Proof.
  intros [[s [_ low]] only].
  destruct (existsb (fun ys=>bill p ys=?bill p xs) pure) eqn:t.
  - apply existsb_exists in t. destruct t as [ys [h e]]. apply Nat.eqb_eq in e.
    exists ys. split;[assumption|]. apply Permutation_sym,only.
    exact (conj (pure_small _ h) (conj e low)).
  - assert (higher:pureFloor p (S (bill p xs))).
    { intros ys h. specialize (low ys (pure_small _ h)).
      destruct (Nat.eq_dec (bill p ys) (bill p xs)) as [e|e];[|lia].
      exfalso. apply Bool.not_true_iff_false in t. apply t.
      apply existsb_exists. exists ys. split;[assumption|now apply Nat.eqb_eq]. }
    pose proof (proj2 (price _ _) higher xs s). lia.
Qed.

Lemma positions (l:list nat) :
  let m := a::b::c::relay::mirror::map repeated l in
  In a m /\ In b m /\ In c m /\ In relay m /\ In mirror m /\
  forall x, In x l -> In (repeated x) m.
Proof.
  intro m. repeat split.
  - now left.
  - right;now left.
  - do 2 right;now left.
  - do 3 right;now left.
  - do 4 right;now left.
  - intros x h. do 5 right. now apply in_map.
Qed.
Lemma seats :
   In a pure /\ In b pure /\ In c pure /\ In relay pure /\ In mirror pure /\
   forall x, In x outposts -> In (repeated x) pure.
Proof. exact (positions outposts). Qed.

Lemma change_prices p v f w i j k zs :
   (forall xs,In xs pure -> bill p xs=v -> bill f xs=w) ->
   usable zs -> paid p v i j k zs -> paid f w i j k zs.
Proof.
  intros lift ok [u [t [l y]]]. destruct seats as [A [B [C [_ [_ E]]]]].
  unfold a in A. unfold b in B. unfold c in C.
  split;[destruct u as [h|h];[now left|right;rewrite <-cost_times;apply lift;[assumption|now rewrite cost_times]]|].
  split;[destruct t as [h|h];[now left|right;rewrite <-cost_times;apply lift;[assumption|now rewrite cost_times]]|].
  split;[destruct l as [h|h];[now left|right;rewrite <-cost_times;apply lift;[assumption|now rewrite cost_times]]|].
  intros x m. specialize (lift _ (E x (ok x m))). unfold repeated in lift.
  specialize (y x m). rewrite !add in lift. lia.
Qed.

Lemma forced p v xs :
   (forall ys, In ys pure -> bill p ys=v -> Permutation ys xs) ->
   forall zs,winner p v zs -> Permutation zs xs.
Proof.
  intros u zs [s [e h]]. apply catalogue in s.
  destruct s as [[i [j [k [ts [a0 l]]]]]|[l|l]].
  - rewrite (rearrange _ _ _ l) in e.
    pose proof (paid_if _ _ _ _ _ _ (quote _ _ (proj1 (price _ _) h)) a0 e) as z.
    apply same_bills. intro f. rewrite (rearrange _ _ _ l).
    refine (all_paid _ _ _ _ _ _ a0 (change_prices p v _ _ _ _ _ _ _ (proj1 a0) z)).
    intros ys m q. exact (rearrange f _ _ (u ys m q)).
  - apply (Permutation_trans l). apply u;[exact (proj1 (proj2 (proj2 (proj2 seats))))|].
    now rewrite <-(rearrange _ _ _ l).
  - apply (Permutation_trans l). apply u;[exact (proj1 (proj2 (proj2 (proj2 (proj2 seats)))))|].
    now rewrite <-(rearrange _ _ _ l).
Qed.
