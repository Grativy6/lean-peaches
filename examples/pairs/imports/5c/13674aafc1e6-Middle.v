(* The q+1 middle layers. Use the upper choice when tied. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths.
Import ListNotations.
Definition low d q := (d+1-q)/2.
Definition layer d q x := low d q<=wt x<=low d q+q.
Definition light d q x :=
  if (low d q <=? wt x) && (wt x <=? low d q+q) then 1 else 0.
Definition seats d q := mass d (light d q).
Lemma active d q x : layer d q x -> light d q x=1.
Proof. unfold layer,light;intros.
  destruct (Nat.leb_spec (low d q) (wt x)),(Nat.leb_spec (wt x) (low d q+q));easy || lia.
Qed.
Lemma color_bound d q xs (paint:mask->nat) :
  NoDup xs -> (forall x,In x xs -> length x=d) ->
  (forall x,In x xs -> paint x<=q) ->
  (forall x y,In x xs -> In y xs -> below x y -> x<>y -> paint x<>paint y) ->
  length xs<=seats d q.
Proof.
  intros N L B P. rewrite <- (number d xs N L). apply compare_cube.
  intros b n c [E [W T]].
  assert (I : forall i,indicator xs (c i)=1 -> In (c i) xs).
  { intros i. unfold indicator. destruct in_dec;easy. }
  apply Nat.le_trans with (m:=Nat.min n (S q)).
  - apply Nat.min_glb.
    + apply unitSum. intros;apply size1.
    + apply separate with (paint:=fun i=>paint (c i)).
      * intros;apply size1.
      * intros i _ A;specialize (B _ (I _ A));lia.
      * intros i j h k a z. apply P;auto using Nat.lt_le_incl.
        intro F. pose proof (W i ltac:(lia)) as G. rewrite F in G.
        specialize (W j k);lia.
  - pose proof (Nat.div_mod (d+1-q) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (d+1-q) 2 ltac:(lia)).
    apply segment with (b:=low d q-b);unfold low;[lia|].
    intros i J. rewrite active;[easy|]. unfold layer,low.
    specialize (W i ltac:(lia));lia.
Qed.

Fixpoint layers d b n :=
  match n with
  | 0=>[]
  | S t=>allSets d b ++ layers d (S b) t
  end.
Lemma layers_in d b n x : In x (layers d b n) <-> length x=d /\ b<=wt x<b+n.
Proof.
  revert b. induction n;intro b;cbn [layers].
  - split;[easy|lia].
  - rewrite in_app_iff,member,IHn. unfold crew. lia.
Qed.
Lemma clean d b n : NoDup (layers d b n).
Proof.
  revert b. induction n;intro b;cbn [layers];[constructor|].
  apply NoDup_app;auto using list_ok.
  intros x A B. apply member in A. apply layers_in in B. unfold crew in A. lia.
Qed.
Lemma howmany d b n :
  length (layers d b n)=run n (fun i=>binom d (b+i)).
Proof.
  revert b. induction n;intro b;[easy|]. cbn [layers run].
  rewrite length_app,list_size,IHn,Nat.add_0_r. f_equal.
  apply Nat.le_antisymm;apply increase;intros;rewrite Nat.add_succ_r;easy.
Qed.

Definition menu d q := layers d (low d q) (S q).
Lemma menu_in d q x : In x (menu d q) <-> length x=d /\ layer d q x.
Proof. unfold menu,layer. rewrite layers_in. lia. Qed.
Theorem total d q : seats d q=length (menu d q).
Proof.
  assert (N : NoDup (menu d q)) by apply clean.
  transitivity (mass d (indicator (menu d q))).
  2: { apply number;[exact N|intros x I;apply menu_in in I;tauto]. }
  apply mass_ext. intros x L. destruct (in_dec eqM x (menu d q)) as [M|M].
  - rewrite member1 by exact M.
    apply active. apply menu_in in M;tauto.
  - rewrite member0 by exact M. rewrite menu_in in M. unfold layer in M.
    unfold light. destruct (Nat.leb_spec (low d q) (wt x)),(Nat.leb_spec (wt x) (low d q+q));easy || lia.
Qed.
Theorem price d q : seats d q=run (S q) (fun i=>binom d (low d q+i)).
Proof. rewrite total. apply howmany. Qed.

Lemma peak d : binom d d=1.
Proof.
  assert (Z : forall n k,n<k -> binom n k=0).
  { induction n;intros [|k] l;cbn;try lia. rewrite !IHn by lia;easy. }
  induction d;[easy|]. cbn [binom]. rewrite IHd,Z by lia;easy.
Qed.
Lemma symmetric n i j : i+j=n -> binom n i=binom n j.
Proof.
  revert i j. induction n;intros i j E;[replace i with j by lia;easy|].
  destruct i,j;try lia.
  - replace j with n by lia. symmetry. apply peak.
  - replace i with n by lia. apply peak.
  - cbn [binom]. rewrite (IHn i (S j)),(IHn (S i) j) by lia;lia.
Qed.
Lemma fixed_price d : seats d 1=binom (S d) (S d / 2).
Proof.
  rewrite price. unfold low. cbn [run].
  replace (d+1-1) with d by lia.
  rewrite !Nat.add_0_r,Nat.add_1_r.
  change (binom (S d) (S (d/2))=binom (S d) (S d/2)).
  pose proof (Nat.div_mod d 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound d 2 ltac:(lia)).
  pose proof (Nat.div_mod (S d) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (S d) 2 ltac:(lia)).
  apply symmetric;lia.
Qed.

