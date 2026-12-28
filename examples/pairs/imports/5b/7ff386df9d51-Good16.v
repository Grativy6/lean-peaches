From Stdlib Require Import Arith List Bool Permutation Lia.
Require Import CutMenus Covers16 Pieces16.
Import ListNotations.
Open Scope bool_scope.

Lemma check_pair i b j c : packed i j =true -> b<48 -> c<48 ->
  validRate (weight i b j c)=true.
Proof.
  intros h u v. unfold packed in h.
  pose proof (proj1 (forallb_forall _ _) h b (proj2 (in_seq 48 0 b) ltac:(lia))) as q.
  exact (proj1 (forallb_forall _ _) q c (proj2 (in_seq 48 0 c) ltac:(lia))).
Qed.

Lemma swap f g : (forall x,f x=g x) -> validRate f=true -> validRate g=true.
Proof.
  intros e a.
  assert (bills:forall xs,bill f xs=bill g xs).
  { induction xs;[reflexivity|]. cbn [bill]. rewrite e,IHxs. reflexivity. }
  unfold validRate in *. cbn zeta in a |- *. rewrite !bills in a.
  destruct (2<=?bill g base8);[exact a|].
  apply (proj1 (Bool.andb_true_iff _ _)) in a. apply Bool.andb_true_iff.
  split;[exact (proj1 a)|]. apply forallb_forall. intros x m. rewrite <- !e.
  exact (proj1 (forallb_forall _ _) (proj2 a) x m).
Qed.

Lemma backwards i b j c : packed j i=true -> b<48 -> c<48 -> validRate (weight i b j c)=true.
Proof.
  intros h l r. refine (swap _ _ _ (check_pair _ c _ b h r l)).
  intro x. unfold weight. destruct (ask i b x),(ask j c x);reflexivity.
Qed.

Lemma extract3 p q r : p && q && r=true -> p=true /\ q=true /\ r=true.
Proof. destruct p,q,r;cbn;intuition discriminate. Qed.

Lemma pass i b j c : i<>j -> b<48 -> c<48 -> validRate (weight i b j c)=true.
Proof.
  intros ne u v.
  destruct (extract3 (packed A B) (packed A C) (packed B C) checked) as [ab [ac bc]].
  destruct i,j; try contradiction.
  - exact (check_pair _ _ _ _ ab u v).
  - exact (check_pair _ _ _ _ ac u v).
  - exact (backwards _ _ _ _ ab u v).
  - exact (check_pair _ _ _ _ bc u v).
  - exact (backwards _ _ _ _ ac u v).
  - exact (backwards _ _ _ _ bc u v).
Qed.

Lemma facts f : validRate f=true ->
  1<=bill f a4 /\ 1<=bill f b4 /\ 1<=bill f c4 /\
  4<=bill f relay /\ 4<=bill f mirror /\
  forall x,In x outposts -> 2<=bill f (eight x).
Proof.
  unfold validRate. cbn zeta. rewrite !Bool.andb_true_iff,!Nat.leb_le.
  intros [[[[[a b] c] d] e] h]. repeat split;try assumption.
  intros x m. unfold eight. rewrite add. cbn [bill]. rewrite Nat.add_0_r.
  destruct (2<=?bill f base8) eqn:E.
  - apply Nat.leb_le in E. lia.
  - apply Nat.leb_le. exact (proj1 (forallb_forall _ _) h x m).
Qed.

Lemma cost_times p n xs : bill p (times n xs)=n*bill p xs.
Proof.
  induction n as [|n h];[reflexivity|].
  unfold times in *. cbn [repeat concat]. rewrite add,h. lia.
Qed.
Lemma pieces_cost p i j k zs :
  bill p (pieces i j k zs)=i*bill p a4+j*bill p b4+k*bill p c4+bill (fun x=>bill p (eight x)) zs.
Proof.
  unfold pieces,clean. rewrite !add,!cost_times.
  assert (m:bill p (flat_map eight zs)=bill (fun x=>bill p (eight x)) zs).
  { induction zs;[reflexivity|]. cbn [flat_map]. rewrite add,IHzs. reflexivity. }
  rewrite m. lia.
Qed.

Lemma units xs : bill (fun _=>1) xs=length xs.
Proof. induction xs;cbn [length bill];lia. Qed.

Lemma listed_ok xs : listed xs -> wins xs /\ length xs=16.
Proof.
  intros [[i [j [k [zs [[good len_] u]]]]]|[u|u]].
  - split.
    + intros r b s c ne a t. pose proof (facts _ (pass r b s c ne a t)) as h.
      destruct h as [x [y [z [_ [_ l]]]]].
      rewrite (rearrange _ _ _ u),pieces_cost.
      assert (d:2*length zs<=bill (fun n=>bill (weight r b s c) (eight n)) zs).
      { clear -good l. induction zs as [|n ns ih];[reflexivity|].
        specialize (ih (fun w m=>good w (or_intror m))).
        pose proof (l n (good n (or_introl eq_refl))). cbn [length bill]. lia. }
      nia.
    + rewrite (Permutation_length u),<-units,pieces_cost.
      assert (D:bill (fun x=>bill (fun _=>1) (eight x)) zs=8*length zs).
      { clear. induction zs;cbn [length bill]. reflexivity.
        change (8+bill (fun x=>bill (fun _=>1) (eight x)) zs=8*S (length zs)). lia. }
      rewrite D. change (i*4+j*4+k*4+8*length zs=16). lia.
  - split;[|exact (Permutation_length u)]. intros i b j c n l r.
    rewrite (rearrange _ _ _ u). pose proof (facts _ (pass i b j c n l r)). tauto.
  - split;[|exact (Permutation_length u)]. intros i b j c n l r.
    rewrite (rearrange _ _ _ u). pose proof (facts _ (pass i b j c n l r)). tauto.
Qed.
