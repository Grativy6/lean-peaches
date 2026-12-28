From Stdlib Require Import List Arith Lia Permutation.
Require Import Covers16 Pieces16 Good16 All16 Once16.
Import ListNotations.

Definition plains n zs :=
  flat_map (fun i=>map (fun j=>pieces i j (n-(i+j)) zs) (seq 0 (n-i+1))) (seq 0 (n+1)).
Definition mixed := flat_map (fun x=>plains 2 [x]) outposts.
Definition twin x y := eight x ++ eight y.
Definition doubleBlocks := flat_map
  (fun x=>map (twin x) (filter (Nat.leb x) outposts)) outposts.
Definition roster := relay::mirror::(plains 4 [] ++ mixed ++ doubleBlocks).

Lemma plain_iff n zs ys : In ys (plains n zs) <->
    exists i j k,i+j+k=n /\ ys=pieces i j k zs.
Proof.
  unfold plains. rewrite in_flat_map. split.
  - intros [i [a b]]. apply in_map_iff in b. destruct b as [j [<- c]].
    apply in_seq in a,c. exists i,j,(n-(i+j)). split;[lia|reflexivity].
  - intros [i [j [k [e ->]]]]. exists i. split;[apply in_seq;lia|].
    apply in_map_iff. exists j. replace (n-(i+j)) with k by lia. split;[reflexivity|apply in_seq;lia].
Qed.

Lemma twins x y : In x outposts -> In y outposts ->
    exists zs,In zs doubleBlocks /\ Permutation (twin x y) zs.
Proof.
  assert (one:forall a b,In a outposts -> In b outposts -> a<=b -> In (twin a b) doubleBlocks).
  { intros a b m n k. apply in_flat_map. exists a. split;[assumption|].
    apply in_map,filter_In. split;[assumption|now apply Nat.leb_le]. }
  intros a b. destruct (le_dec x y).
  - exists (twin x y). split;[apply one;assumption|apply Permutation_refl].
  - exists (twin y x). split;[apply one;try lia;assumption|apply Permutation_app_comm].
Qed.

Lemma gives xs : listed xs -> exists ys,In ys roster /\ Permutation xs ys.
Proof.
  intros [[i [j [k [zs [[g n] e]]]]]|[e|e]].
  - destruct zs as [|x [|y [|z t]]];cbn [length] in n;try lia.
    + exists (pieces i j k []). split;[|assumption]. right;right.
      apply in_or_app;left;apply plain_iff. exists i,j,k. split;[lia|reflexivity].
    + exists (pieces i j k [x]). split;[|assumption]. right;right.
      apply in_or_app;right. apply in_or_app;left. apply in_flat_map. exists x.
      split;[apply g;now left|apply plain_iff]. exists i,j,k. split;[lia|reflexivity].
    + destruct (twins x y (g _ (or_introl eq_refl)) (g _ (or_intror (or_introl eq_refl)))) as [ys [h p]].
      exists ys. split.
      * right;right;apply in_or_app;right;apply in_or_app;right;assumption.
      * replace i with 0 in e by lia. replace j with 0 in e by lia. replace k with 0 in e by lia.
        cbn [pieces clean times concat repeat app flat_map] in e. rewrite app_nil_r in e.
        exact (Permutation_trans e p).
  - exists relay. split;[now left|exact e].
  - exists mirror. split;[right;now left|exact e].
Qed.

Definition Sound (qs:list (list nat)) :=
  forall ys, In ys qs -> forall xs, Permutation xs ys -> listed xs.

Lemma plain_sound n zs : usable zs -> n+2*length zs=4 -> Sound (plains n zs).
Proof.
  intros ok num ys h xs e. apply plain_iff in h. destruct h as [i [j [k [g f]]]].
  left. exists i,j,k,zs. split;[now split;[assumption|lia]|now rewrite <-f].
Qed.
Lemma expand {A:Type} (f:A->list (list nat)) (xs:list A) :
  (forall x, In x xs -> Sound (f x)) -> Sound (flat_map f xs).
Proof.
  intros h ys m. apply in_flat_map in m. destruct m as [x [p a]]. exact (h _ p _ a).
Qed.
Lemma expand_map {A:Type} (f:A->list nat) (xs:list A) :
  (forall x,In x xs->forall ys,Permutation ys (f x)->listed ys) -> Sound (map f xs).
Proof.
  intros h ys m. apply in_map_iff in m. destruct m as [x [<- p]]. exact (h _ p).
Qed.
Lemma mixed_sound : Sound mixed.
Proof.
  unfold mixed. apply expand. intros x p. apply plain_sound;[intros z [<-|[]];exact p|reflexivity].
Qed.
Lemma pair_sound x y : In x outposts -> In y outposts ->
  forall xs, Permutation xs (twin x y) -> listed xs.
Proof.
  intros p q xs e. left. exists 0,0,0,[x;y].
  split;[split;[intros z [<-|[<-|[]]];assumption|reflexivity]|].
  cbn [pieces clean times concat repeat app flat_map]. rewrite app_nil_r. exact e.
Qed.
Lemma double_sound : Sound doubleBlocks.
Proof.
  unfold doubleBlocks. apply expand. intros x p. apply expand_map. intros y q.
  apply filter_In in q. exact (pair_sound x y p (proj1 q)).
Qed.
Lemma together s t : Sound s -> Sound t -> Sound (s++t).
Proof.
  intros a b ys h. apply in_app_iff in h. destruct h;[now apply a|now apply b].
Qed.
Lemma extend s t :
  (forall xs,Permutation xs s -> listed xs) -> Sound t -> Sound (s::t).
Proof. intros a b ys [<-|h];[exact a|exact (b _ h)]. Qed.
Lemma whole : Sound roster.
Proof.
  apply extend;[intros x h;right;left;assumption|].
  apply extend;[intros x h;right;right;assumption|].
  apply together;[apply plain_sound;[intros x h;contradiction|reflexivity]|].
  exact (together _ _ mixed_sound double_sound).
Qed.
Lemma sound xs ys : In ys roster -> Permutation xs ys -> listed xs.
Proof. exact (fun m=>whole _ m xs). Qed.

Theorem actual : represents (fun xs=>wins xs /\ length xs=16) roster.
Proof.
  intro xs. rewrite <-catalogue. split;[apply gives|intros [ys [h a]];exact (sound _ _ h a)].
Qed.
Theorem number : exactCount (fun xs=>wins xs /\ length xs=16) 1949.
Proof.
  exists roster. split;[exact actual|]. split.
  - apply once. vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.
