(* Only the seven fixed roles can appear in the local two-step test.
   Distances and the validity of the pair are checked separately. *)
From Stdlib Require Import Arith List Bool Lia.
Require Import Readers Neighbour Names SevenRoles Places TwoPatterns BuildPair.
Import ListNotations.
Definition pivot p := match p with A=>Eye|B=>End1 end.
Definition minimum (b:bool) := if b then 2 else 1.
Lemma good k p b : fits (house k) (net k p b) (minimum b).
Proof.
  split;[apply loop|]. split;[apply net_sym|]. split.
  - intros [r|i].
    + change (minimum b<=valence k p b (room k r)<=3).
      rewrite gather;destruct r,p,b;vm_compute;lia.
    + change (minimum b<=valence k p b (lane i)<=3).
      rewrite count_lane;destruct p,b,(num i=?k);cbn;lia.
  - destruct p,b.
    + exists (room k Arm);apply (gather k A true Arm).
    + exists (room k End1);apply (gather k A false End1).
    + exists (room k Arm);apply (gather k B true Arm).
    + exists (room k Eye);apply (gather k B false Eye).
Qed.

Definition around p b i := filter (fixed p b i) positions.
Definition lit p b i := existsb (fun r=>count_room p b r=? minimum b) (around p b i).
Definition computed p b := length (filter (lit p b) (around p b (pivot p)))=?1.
Lemma answers p b : computed p b=b.
Proof. destruct p,b;vm_compute;reflexivity. Qed.

Lemma free_port k p b i : hook p b i k=None ->
   neighbours (house k) (net k p b) (room k i)=map (room k) (around p b i).
Proof.
  intro H. unfold neighbours. change (filter (net k p b (room k i))
     (map (room k) positions++map lane (indices (S k)))=map (room k) (around p b i)).
  rewrite filter_app. rewrite (squash (map lane (indices (S k)))).
  - rewrite app_nil_r. unfold around. generalize positions;intro xs;induction xs;[reflexivity|].
    cbn [map filter];change (net k p b (room k i) (room k a)) with (fixed p b i a).
    rewrite IHxs;destruct (fixed p b i a);reflexivity.
  - intros v M;apply in_map_iff in M as [i0 [<- _]].
    change (attached p b i i0=false);unfold attached;now rewrite H.
Qed.
Lemma nobody k p b i : In i (around p b (pivot p)) -> hook p b i k=None.
Proof. unfold around;destruct p,b,i;cbv;intuition discriminate. Qed.
Lemma local_light k p b i : In i (around p b (pivot p)) ->
   touches (house k) (neighbours (house k) (net k p b)) (minimum b) (room k i)
     =lit p b i.
Proof.
  intro N;unfold touches,lit. rewrite (free_port _ _ _ _ (nobody k _ _ _ N)).
  apply eq_true_iff_eq;rewrite !existsb_exists;split.
  - intros [z [Z T]];apply in_map_iff in Z as [r [<- E]].
    exists r;split;[assumption|now rewrite <-(gather k)].
  - intros [r [E T]]. exists (room k r). split;[apply in_map;assumption|].
    now rewrite <-(gather k) in T.
Qed.

Lemma size_filtered {X Y:Type} (f:X->Y) l p q :
   (forall x,In x l -> p (f x)=q x) -> length (filter p (map f l))=length (filter q l).
Proof.
  induction l;intro T;[reflexivity|]. specialize (IHl ltac:(intros;apply T;now right)).
  cbn [map filter];rewrite (T _ (or_introl eq_refl)).
  destruct (q a);cbn [length];congruence.
Qed.
Lemma correct k p b :
   test (house k) (neighbours (house k) (net k p b)) (room k (pivot p)) (minimum b)=b.
Proof.
  transitivity (computed p b);[|apply answers].
  assert (V:hook p b (pivot p) k=None) by (destruct p,b;reflexivity).
  unfold test,computed. rewrite (free_port _ _ _ _ V).
  f_equal. apply size_filtered;intros;now apply local_light.
Qed.
