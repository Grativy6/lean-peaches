From Stdlib Require Import List Arith Lia Permutation.
Require Import Covers16 Pieces16 Good16 All16 Rates16 Cheap16 Ties16.
Import ListNotations.

Definition covered (q:list (list nat)) xs := exists ys,In ys q /\ Permutation xs ys.
Definition atMost (P:list nat->Prop) n :=
    exists qs,length qs<=n /\ forall xs,P xs->covered qs xs.
Definition blends := map (fun j=>pieces 0 j (4-j) []) (seq 0 5).
Definition six q x y :=
   [times 4 q;times 2 q++eight x;times 2 q++eight y;
    repeated x;eight x++eight y;repeated y].

Lemma normal_bill p v i j k zs : distinct p -> ~tied p v -> paid p v i j k zs ->
   forall r, bill r (pieces i j k zs)=
     (i+j+k)*bill r (first p v)+bill (fun x=>bill r (eight x)) zs.
Proof.
  intros h nt [u [w [z _]]] r. rewrite pieces_cost.
  destruct (single_four _ _ h nt) as [f [g l]].
  destruct u as [->|u];[|apply f in u;rewrite u];
    destruct w as [->|w];try (apply g in w;rewrite w);
    destruct z as [->|z];try (apply l in z;rewrite z);ring.
Qed.

Lemma paid_blends p v i j k zs : distinct p -> tied p v ->
   regular i j k zs -> paid p v i j k zs ->
   covered blends (pieces i j k zs).
Proof.
  intros h both [g len_] [[->|a0] [_ [_ b0]]].
  - assert (z:zs=[]).
    { destruct zs as [|x s];[reflexivity|].
      exfalso. exact (clash p v x h both (g _ (or_introl eq_refl)) (b0 _ (or_introl eq_refl))). }
    subst zs. cbn [length] in len_. replace k with (4-j) by lia.
    exists (pieces 0 j (4-j) []). split;[apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia]|apply Permutation_refl].
  - destruct both. destruct (unequal _ h). lia.
Qed.

Lemma normal_piece p v i j k zs : distinct p -> ~tied p v ->
   regular i j k zs -> paid p v i j k zs ->
   Permutation (pieces i j k zs) (times (4-2*length zs) (first p v)++flat_map eight zs).
Proof.
  intros h nt [g len_] e. apply same_bills. intro f.
  rewrite (normal_bill _ _ _ _ _ _ h nt e),add,cost_times.
  replace (4-2*length zs) with (i+j+k) by lia. f_equal.
  clear. induction zs as [|x s ih];[reflexivity|]. cbn [flat_map]. rewrite add,<-ih. reflexivity.
Qed.

Lemma group_six q x y zs : length zs<=2 -> (forall z,In z zs -> z=x \/ z=y) ->
  covered (six q x y) (times (4-2*length zs) q++flat_map eight zs).
Proof.
  intros l e. destruct zs as [|z [|t [|s u]]];cbn [length] in l;try lia.
  - rewrite app_nil_r. exists (times 4 q). split;[now left|apply Permutation_refl].
  - specialize (e z (or_introl eq_refl)). cbn [length flat_map]. rewrite app_nil_r.
    destruct e as [-> | ->];eexists;split;[right;left;reflexivity|apply Permutation_refl|
      right;right;left;reflexivity|apply Permutation_refl].
  - pose proof (e z (or_introl eq_refl)) as r. pose proof (e t (or_intror (or_introl eq_refl))) as s.
    change (covered (six q x y) (eight z++(eight t++[]))). rewrite app_nil_r.
    destruct r as [-> | ->],s as [-> | ->].
    + exists (repeated x). split;[do 3 right;now left|apply Permutation_refl].
    + exists (eight x++eight y). split;[do 4 right;now left|apply Permutation_refl].
    + exists (eight x++eight y). split;[do 4 right;now left|apply Permutation_app_comm].
    + exists (repeated y). split;[do 5 right;now left|apply Permutation_refl].
Qed.

Open Scope bool_scope.
Definition rest p v :=
  if (4*bill p b4=?v) && (4*bill p c4=?v) then blends
  else six (first p v) (choose p v 32) (choose p v 33).

Lemma options p v i j k zs : distinct p -> regular i j k zs ->
    paid p v i j k zs -> covered (rest p v) (pieces i j k zs).
Proof.
  intros h g e. unfold rest.
  destruct (andb (4*bill p b4=?v) (4*bill p c4=?v)) eqn:t.
  - rewrite Bool.andb_true_iff,!Nat.eqb_eq in t. exact (paid_blends _ _ _ _ _ _ h t g e).
  - assert (nt:~tied p v) by
      (intros [a b];rewrite a,b,!Nat.eqb_refl in t;discriminate).
    pose proof (normal_piece _ _ _ _ _ _ h nt g e) as m.
    destruct g as [use_ len_]. destruct e as [_ [_ [_ cheap]]].
    destruct (group_six (first p v) (choose p v 32) (choose p v 33) zs ltac:(lia)
      (fun z a=>two_choices p v z h (use_ z a) (cheap z a))) as [ys [m0 r]].
    exists ys;split;[exact m0|exact (Permutation_trans m r)].
Qed.

Theorem upper p v : distinct p -> atMost (winner p v) 8.
Proof.
  intro h. exists (relay::mirror::rest p v). split.
  - unfold rest. destruct (andb _ _);cbn [blends seq map six length];lia.
  - intros xs [s [e low]]. apply catalogue in s.
    destruct s as [[i [j [k [zs [g m]]]]]|[m|m]].
    + pose proof (quote _ _ (proj1 (price p v) low)) as q.
      rewrite (rearrange _ _ _ m) in e.
      pose proof (paid_if _ _ _ _ _ _ q g e) as r.
      destruct (options _ _ _ _ _ _ h g r) as [ys [a b]].
      exists ys;split;[right;right;exact a|exact (Permutation_trans m b)].
    + exists relay. split;[now left|assumption].
    + exists mirror. split;[right;now left|assumption].
Qed.
