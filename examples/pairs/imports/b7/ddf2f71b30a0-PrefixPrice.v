From Stdlib Require Import Arith Lia ZArith.
Require Import FixedCosts MoveTriple ReadIndex Triples DigitPair Routes Walk
     FirstTwo CountFour ReturnCounts.
Open Scope nat_scope.

Definition lane b := b=59 \/ b=78.
Theorem first_cost b g w : lane b -> cost b 1 g w (2*g+2*w).
Proof.
  intros [->| ->].
  - replace (2*g+2*w) with (price_at 0 g w false) by (unfold price_at;cbn [price];rewrite Nat.pow_0_r;lia).
    exact (initial_count 59 false 0 g w (proj1 open_cases) ltac:(unfold when;lia)).
  - replace (2*g+2*w) with (price_at 0 g w true) by (unfold price_at;cbn [price];rewrite Nat.pow_0_r;lia).
    exact (initial_count 78 true 0 g w (proj2 open_cases) ltac:(unfold when;lia)).
Qed.

Definition witness b s y t := forall i j,
   exists v,watch (append b s i) s y t v /\ watch (append b s (i+4^t*j)) s y t v.

Lemma stable_step b s y t (G:nat->action) :
   (forall r,r<4 -> rule (append b s r) s y (G r)) ->
   (forall r p go, r<4 -> live (append b s r) (S s) (child y s p) go ->
     witness (append b s r) (S s) (child y s p) t) ->
   witness b s y (S t).
Proof.
  intros H E i j. pose proof (Nat.div_mod_eq i 4) as D.
  pose proof (Nat.mod_upper_bound i 4 ltac:(lia)) as R.
  set (r:=i mod 4) in *. set (q:=i/4) in *.
  replace (i+4^(S t)*j) with (r+4*(q+4^t*j)) by (rewrite Nat.pow_succ_r';nia).
  replace i with (r+4*q) by lia.
  rewrite <- !append_more. specialize (H r R). destruct (G r) as [| |[|] go|].
  - destruct H as [L A]. exists missing. split;apply lose;split;auto.
  - destruct H as [L A]. exists parted. split;apply divide;split;auto.
  - destruct H as [L [A U]]. destruct (E _ _ _ R U q j) as [v [X Y]].
    exists v. split;apply east;auto;split;auto.
  - destruct H as [L [A U]]. destruct (E _ _ _ R U q j) as [v [X Y]].
    exists v. split;apply west;auto;split;auto.
  - contradiction.
Qed.
Lemma stable_live b s y t go : live b s y go -> s+t<=41 -> witness b s y t.
Proof.
  revert b s y go. induction t as [|t IH];intros b s y go H T.
  - intros i j. exists waiting;split;constructor.
  - destruct (routes _ _ _ _ H ltac:(lia)) as [c [l [q [a [V [_ L]]]]]].
    pose proof (proj1 (all_four _ _ _ _ V)) as G.
    apply (stable_step b s y t (plan c l q a)).
    + intros r R;apply L,G;auto.
    + intros r p u R U;apply (IH _ _ _ _ U);lia.
Qed.
Definition atWord b t i := watch (b+i*128) 0 0%Z t.
Theorem stable_ending b t i j : lane b -> t<=41 ->
   exists v,atWord b t (i+4^t*j) v /\ atWord b t i v.
Proof.
  intros H T. assert (C:witness b 0 0%Z t).
  { destruct t as [|t];[intros p q;exists waiting;split;constructor|].
    assert (P:exists go,forall r,r<4 -> rule (append b 0 r) 0 0%Z (first_action go r)).
    { destruct H as [->| ->];[exists false;apply open_cases|exists true;apply open_cases]. }
    destruct P as [go U]. apply (stable_step _ _ _ _ _ U).
    intros r p u R L;apply (stable_live _ _ _ _ _ L);lia. }
  destruct (C i j) as [v [P Q]]. exists v;split;[exact Q|exact P].
Qed.

Inductive work b : nat->nat->Prop :=
| zero : work b 0 0
| more t n p : work b t n -> cost b t 0 1 p -> work b (S t) (n+4*p).
Theorem unique_work b t u v : work b t u -> work b t v -> u=v.
Proof.
  intro H. revert v. induction H;intros v V;inversion V;subst;auto.
  pose proof (IHwork n0 H2).

  pose proof (bill_unique _ _ _ _ _ _ _ _ H0 H3).
  lia.
Qed.
Lemma two b : lane b -> work b 2 12.
Proof.
  intro U. exact (more b 1 4 2 (more b 0 0 1 (zero b) (remaining b 0 0%Z 0 1))
    (first_cost b 0 1 U)).
Qed.
Theorem stop_cost t : 2<=t -> work 59 t 12.
Proof.
  intro L. induction L as [|t L I];[apply two;left;easy|].
  destruct (odd_case t 0 1 L) as [z [C D]].
  replace z with 0 in C by lia. exact (more _ _ _ _ I C).
Qed.
Theorem regular_cost t : 2<=t<=42 -> work 78 t (16*t-20).
Proof.
  intros [L H]. induction L as [|t L I];[apply two;right;easy|].
  pose proof (proj1 (proj2 (proj2 (ten t ltac:(lia))))) as C.
  replace (16*S t-20) with (16*t-20+4*4) by lia. exact (more _ _ _ _ (I ltac:(lia)) C).
Qed.
Theorem bill t : 2<=t<=42 ->
  exists u v,work 59 t u /\ work 78 t v /\ u+v+8=16*t.
Proof.
  intro H. exists 12,(16*t-20). split;[apply stop_cost;lia|].
  split;[now apply regular_cost|lia].
Qed.
