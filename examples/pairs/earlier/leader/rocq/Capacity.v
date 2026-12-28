From Stdlib Require Import Arith Lia List.

Section PrefixCounts.
  Variable code : nat -> nat.

  (* Count the positions in [0,k) whose symbol passes p. *)
  Local Fixpoint tally (p : nat -> bool) (k : nat) : nat :=
    match k with
    | 0 => 0
    | S j => if p (code j) then S (tally p j) else tally p j
    end.

  Local Lemma tally_zero (k : nat) :
      tally (fun x => x <? 0) k = 0.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - cbn [tally]. destruct (Nat.ltb_spec (code k) 0); lia.
  Qed.

  Local Lemma tally_all (k u : nat)
      (bounded : forall i, i < k -> code i < u) :
      tally (fun x => x <? u) k = k.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - cbn [tally]. destruct (Nat.ltb_spec (code k) u).
      + f_equal. apply IH. intros i Hi. apply bounded. lia.
      + specialize (bounded k (Nat.lt_succ_diag_r _)). lia.
  Qed.

  (* Adding symbol a to the alphabet counts exactly its occurrences. *)
  Local Lemma tally_step (k a : nat) :
      tally (fun x => x <? S a) k =
      tally (fun x => x <? a) k + tally (fun x => x =? a) k.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - cbn [tally].
      destruct (Nat.ltb_spec (code k) (S a)), (Nat.ltb_spec (code k) a),
               (Nat.eqb_spec (code k) a); lia.
  Qed.

  Variables n h : nat.
  Hypothesis space : forall i j, i < j -> j < n -> code i = code j ->
      h <= j - i /\ h <= n + i - j.

  (* Keep the first and most recent occurrences. Each new occurrence
     advances the right endpoint by at least h. The extra h on the
     right accounts for the first occurrence, which has no predecessor
     within the prefix. *)
  Local Lemma endpoints (a k : nat) (Hk : k <= n) :
      tally (fun x => x =? a) k = 0 \/
      exists i j, i <= j /\ j < k /\ code i = a /\ code j = a /\
        i + h * tally (fun x => x =? a) k <= j + h.
  Proof.
    induction k as [|k IH].
    - left. reflexivity.
    - specialize (IH ltac:(lia)). cbn [tally].
      destruct (Nat.eqb_spec (code k) a) as [E|E].
      + right. rewrite Nat.mul_succ_r.
        destruct IH as [zero | (i & j & Hij & Hjk & Ei & Ej & span)].
        * exists k, k. rewrite zero, Nat.mul_0_r. repeat split; lia.
        * destruct (space j k Hjk Hk (eq_trans Ej (eq_sym E))) as [gap _].
          exists i, k. repeat split; lia.
      + destruct IH as [zero | (i & j & Hij & Hjk & Ei & Ej & span)].
        * left. exact zero.
        * right. exists i, j. repeat split; lia.
  Qed.

  (* The final gap runs from j through the end of the ring back to i.
     For a singleton that gap is the whole ring. *)
  Local Lemma symbol_bound (hh : 1 <= h <= n) (a : nat) :
      tally (fun x => x =? a) n <= n / h.
  Proof.
    destruct (endpoints a n (Nat.le_refl _))
      as [zero | (i & j & Hij & Hjn & Ei & Ej & span)].
    - rewrite zero. apply Nat.le_0_l.
    - apply Nat.div_le_lower_bound; [lia|].
      destruct (Nat.eq_dec i j) as [same|different]; [lia|].
      destruct (space i j ltac:(lia) Hjn (eq_trans Ei (eq_sym Ej))) as [_ gap].
      lia.
  Qed.
End PrefixCounts.

Theorem capacity (n h u : nat) (code : nat -> nat)
    (hh : 1 <= h <= n)
    (bounded : forall i, i < n -> code i < u)
    (space : forall i j, i < j -> j < n -> code i = code j ->
      h <= j - i /\ h <= n+i-j) :
    n <= u * (n / h).
Proof.
  (* Sum the individual floor bounds, one symbol at a time. *)
  assert (total : forall t, tally code (fun x => x <? t) n <= t * (n / h)).
  { intro t. induction t as [|t IH].
    - rewrite tally_zero. apply Nat.le_0_l.
    - rewrite tally_step, Nat.mul_succ_l.
      apply Nat.add_le_mono; [exact IH|].
      apply (symbol_bound code n h space hh t). }
  specialize (total u). rewrite (tally_all code n u bounded) in total.
  exact total.
Qed.
