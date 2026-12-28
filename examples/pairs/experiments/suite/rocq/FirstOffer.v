From Stdlib Require Import Arith Lia Bool List PeanoNat.
Import ListNotations.

Definition zero := 0.
Definition one := 1.
Definition four := 4.
Definition five := 5.
Definition sixteen := 16.
Definition seventeen := 17.
Definition yes := true.
Definition no := false.
Definition eqB (b c : bool) := b = c.
Definition leN (a b : nat) := a <= b.
Definition succN := S.
Definition power (n : nat) := 2^n.
Definition both (p q : Prop) := p /\ q.
Definition either (p q : Prop) := p \/ q.
Definition implies (p q : Prop) := p -> q.
Definition iffP (p q : Prop) := p <-> q.
Definition deny (p : Prop) := ~p.
Definition allN (p : nat -> Prop) := forall i, p i.
Definition allId (n : nat) (p : nat -> Prop) := forall i, i < n -> p i.
Definition valid (n : nat) (h : list nat) := forall i, In i h -> i < n.
Definition allHistory (n : nat) (p : list nat -> Prop) := forall h, valid n h -> p h.

Record Machine := {start : nat; step : nat -> nat -> nat; charge : nat -> nat -> bool}.
Definition bounded n m L := start L < m /\
  forall q i, q < m -> i < n -> step L q i < m.
Definition someMachine (n m : nat) (p : Machine -> Prop) := exists L, bounded n m L /\ p L.

Fixpoint after L (h : list nat) :=
  match h with
  | [] => start L
  | i :: t => step L (after L t) i
  end.
Definition ask (_n _m : nat) L h i := charge L (after L h) i.
Definition fresh (_n : nat) (h : list nat) (i : nat) := ~In i h.

Fixpoint allowed (h : list nat) : Prop :=
  match h with
  | [] => True
  | i :: t => (~In i t \/ hd_error t = Some i) /\ allowed t
  end.
Definition blocks (_n : nat) (h : list nat) (i : nat) := allowed (i :: h).
Definition oneRun := [0;0;0].
Definition doubleRun := [1;1;0;0].
Definition separated := [0;1;0].
Definition allMask (_n : nat) (p : (nat -> bool) -> Prop) := forall f, p f.
Definition someHistory n (p : list nat -> Prop) := exists h, valid n h /\ p h.
Definition present (_n : nat) (h : list nat) (i : nat) := In i h.
Definition sameId (_n : nat) (i j : nat) := i = j.
Definition latest (_n : nat) (h : list nat) (i : nat) := hd_error h = Some i.

Definition Serves : nat -> nat -> bool -> Prop :=
fun n slots free =>
  someMachine n slots (fun L =>
    allHistory n (fun h => allId n (fun i =>
      implies (either (eqB free yes) (blocks n h i))
        (iffP (eqB (ask n slots L h i) yes) (fresh n h i)))))
.

Definition StateLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (Serves n slots yes) (leN (power n) slots)))
.

Definition BitLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (Serves n (power b) yes) (leN n b)))
.

Definition NextLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (Serves n slots no) (leN (succN n) slots)))
.

Definition BudgetLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (Serves n (power b) no) (leN (succN n) (power b))))
.

Definition PriceLaw : Prop :=
both (Serves seventeen (power seventeen) yes)
  (both (deny (Serves seventeen (power sixteen) yes))
    (both (Serves seventeen (power five) no)
      (deny (Serves seventeen (power four) no))))
.

Definition EmptyLaw : Prop :=
both (Serves zero one no) (deny (Serves zero zero no))
.

Definition PatternLaw : Prop :=
both (allowed oneRun) (both (allowed doubleRun) (deny (allowed separated)))
.

Definition AuditLaw : Prop :=
allN (fun n => allHistory n (fun h => allHistory n (fun g =>
  implies (allowed h) (implies (allowed g)
    (iffP
      (allId n (fun i => both (iffP (fresh n h i) (fresh n g i))
                              (iffP (blocks n h i) (blocks n g i))))
      (allId n (fun i => both (iffP (fresh n h i) (fresh n g i))
                              (iffP (latest n h i) (latest n g i)))))))))
.

Definition RangeLaw : Prop :=
allN (fun n => allId n (fun i => allMask n (fun keep =>
  someHistory n (fun h => both (allowed h) (both (latest n h i)
    (allId n (fun j => iffP (present n h j)
      (either (sameId n j i) (eqB (keep j) yes)))))))))
.

Lemma fits_after n m L (fit : bounded n m L) h :
  valid n h -> after L h < m.
Proof.
  intros ok. induction h as [|i t ih].
  - exact (proj1 fit).
  - cbn. apply (proj2 fit).
    + apply ih. intros x hx. apply ok. now right.
    + apply ok. now left.
Qed.

Lemma fit_count (a b : nat) (f : nat -> nat)
    (fits : forall x, x < a -> f x < b)
    (inj : forall x y, x < a -> y < a -> f x = f y -> x = y) : a <= b.
Proof.
  assert (sub : incl (map f (seq 0 a)) (seq 0 b)).
  { intros y hy. apply in_map_iff in hy as [x [<- hx]].
    apply in_seq in hx. apply in_seq. specialize (fits x ltac:(lia)). lia. }
  assert (nodup : forall xs, (forall x, In x xs -> x < a) -> NoDup xs -> NoDup (map f xs)).
  { intros xs ok uniq. induction uniq as [|x xs outside tail ih].
    - constructor.
    - cbn. constructor.
      + intro inside. apply in_map_iff in inside as [y [e seen]].
        assert (xy : y = x) by (apply inj; [apply ok; now right|apply ok; now left|assumption]).
        subst y. contradiction.
      + apply ih. intros y hy. apply ok. now right. }
  assert (bound : forall x, In x (seq 0 a) -> x < a)
    by (intros x hx; apply in_seq in hx; lia).
  pose proof (NoDup_incl_length (nodup _ bound (seq_NoDup a 0)) sub) as h.
  now rewrite length_map, !length_seq in h.
Qed.

Definition history n x := filter (Nat.testbit x) (seq 0 n).

Lemma recorded n x i :
    In i (history n x) <-> i < n /\ Nat.testbit x i = true.
Proof. unfold history. rewrite filter_In, in_seq. intuition lia. Qed.

Lemma high x n i : x < 2^n -> n <= i -> Nat.testbit x i = false.
Proof.
  intros small big. pose proof (Nat.mod_pow2_bits_high x n i big) as h.
  now rewrite Nat.mod_small in h.
Qed.

Lemma need_all n m : Serves n m yes -> 2^n <= m.
Proof.
  intros [L [fit ok]].
  assert (v : forall x, valid n (history n x)).
  { intros x i inside. exact (proj1 (proj1 (recorded _ _ _) inside)). }
  apply (fit_count _ _ (fun x => after L (history n x))).
  - intros x _. apply (fits_after _ _ _ fit _ (v x)).
  - intros x y hx hy same. apply Nat.bits_inj. intros i.
    destruct (Nat.lt_ge_cases i n) as [hi|hi].
    + pose proof (ok (history n x) (v x) i hi (or_introl eq_refl)) as a.
      pose proof (ok (history n y) (v y) i hi (or_introl eq_refl)) as b.
      unfold iffP, eqB, fresh, ask in a,b.
      rewrite same, recorded in a. rewrite recorded in b.
      destruct (Nat.testbit x i), (Nat.testbit y i); intuition congruence.
    + rewrite (high x n i hx hi), (high y n i hy hi). reflexivity.
Qed.

Definition register n :=
  {| start := 0; step := fun q i => Nat.lor q (2^i) mod 2^n;
     charge := fun q i => negb (Nat.testbit q i) |}.

Lemma seen_bit n h i (hi : i < n) :
   Nat.testbit (after (register n) h) i = true <-> In i h.
Proof.
  induction h as [|x t ih].
  - change (Nat.testbit 0 i = true <-> False).
    rewrite (high 0 0 i); [intuition discriminate|cbn; lia|lia].
  - change (Nat.testbit (Nat.lor (after (register n) t) (2^x) mod 2^n) i = true <->
            x = i \/ In i t).
    rewrite Nat.mod_pow2_bits_low by exact hi.
    rewrite Nat.lor_spec, orb_true_iff, ih.
    destruct (Nat.eq_dec x i) as [->|diff].
    + rewrite Nat.pow2_bits_true. tauto.
    + rewrite Nat.pow2_bits_false by exact diff. intuition congruence.
Qed.

Theorem state_law : StateLaw.
Proof.
  intros n slots. split; [apply need_all|].
  intro room. unfold leN, power in room.
  assert (nz : 2^n <> 0) by (apply Nat.pow_nonzero; lia).
  exists (register n). split.
  - unfold bounded. split.
    + change (0 < slots). lia.
    + intros q i _ _. change (Nat.lor q (2^i) mod 2^n < slots).
      pose proof (Nat.mod_upper_bound (Nat.lor q (2^i)) (2^n) nz). lia.
  - intros h _ i hi _.
    change (negb (Nat.testbit (after (register n) h) i) = true <-> ~In i h).
    rewrite negb_true_iff, <- (seen_bit n h i hi).
    destruct (Nat.testbit (after (register n) h) i); intuition discriminate.
Qed.

Theorem bit_law : BitLaw.
Proof.
  intros n b. unfold iffP. rewrite (state_law n (power b)).
  symmetry. apply Nat.pow_le_mono_r_iff. lia.
Qed.

Definition shot k := match k with 0 => [] | S i => [i] end.

Lemma need_last n m : Serves n m no -> S n <= m.
Proof.
  intros [L [fit ok]].
  assert (v : forall k, k < S n -> valid n (shot k)).
  { intros [|i] hi j hj; cbn in hj; intuition lia. }
  assert (reply : forall k i, k < S n -> i < n ->
              charge L (after L (shot k)) i = true <-> k <> S i).
  { intros k i hk hi.
    assert (block : blocks n (shot k) i).
    { unfold blocks. destruct k as [|j]; cbn.
      - tauto.
      - destruct (Nat.eq_dec i j); intuition congruence. }
    specialize (ok _ (v k hk) i hi (or_intror block)).
    unfold iffP, eqB, yes, ask, fresh in ok. rewrite ok.
    destruct k; cbn; intuition congruence. }
  apply (fit_count _ _ (fun k => after L (shot k))).
  - intros k hk. apply (fits_after _ _ _ fit _ (v k hk)).
  - intros x y hx hy same.
    assert (ident : forall i, i < n -> (x <> S i <-> y <> S i)).
    { intros i hi. rewrite <- (reply x i hx hi), <- (reply y i hy hi). now rewrite same. }
    destruct x as [|i], y as [|j]; try reflexivity.
    + specialize (ident j ltac:(lia)). lia.
    + specialize (ident i ltac:(lia)). lia.
    + specialize (ident i ltac:(lia)). lia.
Qed.

Definition previous :=
  {| start := 0; step := fun _ i => S i; charge := fun q i => negb (Nat.eqb q (S i)) |}.

Theorem next_law : NextLaw.
Proof.
  intros n slots. split; [apply need_last|]. intro enough.
  unfold leN, succN in enough. exists previous. split.
  - unfold bounded. cbn. split; [lia|intros; lia].
  - intros h _ i hi [bad|good]; [discriminate bad|].
    unfold blocks in good. unfold iffP, eqB, ask, fresh, yes.
    destruct h as [|j t].
    + cbn. tauto.
    + change (negb (Nat.eqb (S j) (S i)) = true <-> ~In i (j::t)).
      rewrite negb_true_iff, Nat.eqb_neq. cbn in good |- *. intuition congruence.
Qed.

Theorem budget_law : BudgetLaw.
Proof. intros n b. apply next_law. Qed.

Theorem price_law : PriceLaw.
Proof.
  split.
  - apply (proj2 (bit_law _ _)). unfold leN. lia.
  - split.
    + intro bad. apply (proj1 (bit_law _ _)) in bad. unfold leN, seventeen, sixteen in bad. lia.
    + split.
      * apply (proj2 (budget_law _ _)). vm_compute. lia.
      * intro bad. apply (proj1 (budget_law _ _)) in bad. vm_compute in bad. lia.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  split.
  - apply (proj2 (next_law _ _)). unfold leN, zero, one, succN. lia.
  - intro bad. apply (proj1 (next_law _ _)) in bad. unfold leN, zero, succN in bad. lia.
Qed.

Theorem pattern_law : PatternLaw.
Proof.
  unfold PatternLaw, both, deny, oneRun, doubleRun, separated. cbn. intuition congruence.
Qed.

Lemma latest_iff n h i : allowed h ->
    (latest n h i <-> blocks n h i /\ ~fresh n h i).
Proof.
  intro good. split.
  - intro last. split.
    + split; [now right|assumption].
    + destruct h as [|j t]; unfold latest in last; cbn in last; [discriminate|].
      inversion last. unfold fresh. cbn. tauto.
  - intros [[either fresh_tail] seen]. unfold fresh in seen. unfold latest. tauto.
Qed.

Theorem audit_law : AuditLaw.
Proof.
  intros n h _ g _ hh hg. split.
  - intros same i hi. specialize (same i hi) as [a b].
    split; [assumption|]. unfold iffP in *.
    rewrite (latest_iff _ _ _ hh), (latest_iff _ _ _ hg). tauto.
  - intros same i hi. specialize (same i hi) as [a b].
    split; [assumption|]. unfold iffP, fresh, latest in *. unfold blocks. cbn. tauto.
Qed.

Lemma simple_allowed h : NoDup h -> allowed h.
Proof.
  intros d. induction d; cbn; tauto.
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros n i hi keep.
  set (earlier := filter (fun j => negb (j =? i) && keep j) (seq 0 n)).
  assert (inside : forall j, In j earlier <-> j < n /\ j <> i /\ keep j = true).
  { intro j. unfold earlier. rewrite filter_In, in_seq, andb_true_iff, negb_true_iff, Nat.eqb_neq.
    intuition lia. }
  exists (i::earlier). split.
  - intros j [<-|hj]; [exact hi|]. now apply inside in hj as [lim _].
  - split.
    + apply simple_allowed. constructor.
      * rewrite inside. tauto.
      * apply NoDup_filter, seq_NoDup.
    + split; [reflexivity|]. intros j hj. unfold iffP, present, either, sameId, eqB, yes.
      cbn. rewrite inside. destruct (Nat.eq_dec i j); intuition congruence.
Qed.
