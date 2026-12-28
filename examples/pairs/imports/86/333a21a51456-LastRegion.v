(* At c=k the prefix is already the final polynomial. A stationary
   branch needs a genuine emptiness certificate for the upper bound. *)
From Stdlib Require Import Arith List ZArith Lia Ring.
Require Import PolynomialRows SplitRows ScaledRows WordScale RawPrefix LowTape
        MixedTail WordLifts ExactLists OneRegion.
Open Scope bool_scope.
Open Scope Z_scope.

Definition calm b a d c v :=
  let p:=S (v+rate c) in let n:=((p-1)/d)%nat in
  (p<=?S n*d)%nat &&
  first_only d p (bits (v+rate c)) (fst (sweep2 (cap p) n a b c)).

Lemma stationary i f :
   deep (S i) (fun t=>f t-bits i) -> slope i false f.
Proof.
  intro D.
  assert (X:slope i false (fun _=>bits i)).
  { split.
    - exists 1;split;[ring|intro;exists 0;ring].
    - intros t h;exists 0;unfold digit;ring. }
  eapply slope_same;[exact (preserve _ _ _ _ X D)|intros;ring].
Qed.

Lemma calm_ok k a d v : calm (Z.of_nat k) a d k v=true ->
    slope v false (disk (prefix k k) a d).
Proof.
  unfold calm. set (p:=S (v+rate k)). set (n:=((p-1)/d)%nat).
  rewrite Bool.andb_true_iff,Nat.leb_le. intros [E X].
  pose proof (alignment p n a k d k E) as B.
  destruct (sweep2 _ _ _ _ _) as [xs ys]. destruct B as [_ [U _]].
  eapply (undo _ (rate k) (fact k));[apply smooth_disk,smooth_prefix|apply nz_fac|easy|].
  apply stationary;exact (first_read _ _ _ _ _ U X).
Qed.

Definition terminal b a d k v (live:bool) :=
  if live then checkDisk b a d k v true else
  if (k=?O)%nat then true else calm b a d k v.
Lemma terminal_ok k a d v live :
   terminal (Z.of_nat k) a d k v live=true ->
   exists r,slope r live (disk (prefix k k) a d).
Proof.
  destruct live;cbn [terminal].
  - intro E;exists v;apply checked_disk,E.
  - destruct (Nat.eqb_spec k O).
    + subst k. intro. exists O. apply stationary.
      change (deep 1 (fun _=>1-1)). apply deep_const,Z.divide_0_r.
    + intro E;exists v;apply calm_ok,E.
Qed.

Lemma final_count k q a d v live :
    0<=a<bits d -> (d<=q)%nat -> terminal (Z.of_nat k) a d k v live=true ->
    counts (portion k a d q) (digit live).
Proof.
  intros A E R.
  destruct (terminal_ok _ _ _ _ _ R) as [r F].
  eapply relabel with (g:=fun z=>z mod bits d)
                     (P:=fun y=>live=true /\ y=a);[exact (maybe live a)| |].
  - intros z [G W]. split;[|assumption].
    apply (which_word _ _ _ _ _ A F).
    rewrite <-W;exact (down _ _ _ _ G E).
  - intros y [B ->];subst live.
    destruct (one_word _ _ _ _ q E A F) as [z [Z0 [U P]]].
    exists z;split;[split;assumption|]. split;[assumption|].
    intros w [L _];apply P,L.
Qed.
