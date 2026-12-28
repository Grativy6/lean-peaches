From Stdlib Require Import Arith Lia Bool List.
Require Import RunNames.

Definition someN (p : nat -> Prop) := exists i, p i.
Definition below := Nat.ltb.
Definition subN := Nat.sub.
Definition fifteen := 15.
Definition thirtyTwo := 32.
Definition twin (n : nat) (run : nat -> nat) (i : nat) :=
  existsb (fun j => negb (Nat.eqb i j) && Nat.eqb (run i) (run j)) (seq 0 n).
Definition width (n : nat) (key : nat -> nat) :=
  length (nodup Nat.eq_dec (map key (seq 0 n))).

Definition Seats : nat -> nat -> Prop :=
fun n slots =>
  someMap (fun tag => both (Fits n slots tag)
    (someCompare (fun allow => allN (fun i => allN (fun j =>
      implies (ltN i n) (implies (ltN j n)
        (eqB (allow (tag i) j) (sameN i j))))))))
.

Definition SeatLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (Seats n slots) (leN n slots)))
.

Definition ChairLaw : Prop :=
both (deny (Seats seventeen (power four))) (Seats seventeen (power five))
.

Definition Other : nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n run tag =>
  someCompare (fun read => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n) (implies (neN i j)
      (eqB (read (tag i) (tag j)) (sameN (run i) (run j))))))))
.

Definition TwinLaw : Prop :=
allN (fun n => allMap (fun run => allN (fun i =>
  iffP (eqB (twin n run i) lit)
    (someN (fun k => both (ltN k n) (both (neN i k) (eqN (run i) (run k))))))))
.

Definition Bucket : nat -> (nat -> nat) -> nat -> nat :=
fun n run i => choose (twin n run i) (successor (run i)) zero
.

Definition BucketLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Other n run tag) (Recover n (Bucket n run) tag))))
.

Definition Price : nat -> (nat -> nat) -> nat -> Prop :=
fun n run slots => someMap (fun tag => both (Fits n slots tag) (Other n run tag))
.

Definition Full : nat -> (nat -> nat) -> nat -> Prop :=
fun n run slots => someMap (fun tag => both (Fits n slots tag) (Recognize n run tag))
.

Definition WidthLaw : Prop :=
allN (fun n => allMap (fun key => allN (fun slots =>
  iffP (someMap (fun tag => both (Fits n slots tag) (Recover n key tag)))
    (leN (width n key) slots))))
.

Definition CostLaw : Prop :=
allN (fun n => allMap (fun run => allN (fun slots =>
  both (iffP (Price n run slots) (leN (width n (Bucket n run)) slots))
       (iffP (Full n run slots) (leN (width n run) slots)))))
.

Definition Demo : nat -> nat :=
fun i => choose (below i seventeen) i (subN i seventeen)
.

Definition RosterLaw : Prop :=
allN (fun i =>
  both (implies (ltN i seventeen) (eqN (Demo i) i))
       (implies (ltN i fifteen) (eqN (Demo (addN seventeen i)) i)))
.

Definition SavingsLaw : Prop :=
both (Price thirtyTwo Demo (power four))
  (both (deny (Price thirtyTwo Demo fifteen))
    (both (deny (Full thirtyTwo Demo (power four)))
          (Full thirtyTwo Demo (power five))))
.

Definition AliasLimitLaw : Prop :=
both (Other two (fun i => i) (fun _i => zero))
  (deny (Recognize two (fun i => i) (fun _i => zero)))
.

Definition AppendAt : nat -> (nat -> nat) -> nat -> nat -> nat :=
fun n f k i => choose (sameN i n) (f k) (f i)
.

Definition AddLabel : nat -> (nat -> nat) -> nat -> nat -> nat :=
fun n tag fresh i => choose (sameN i n) fresh (tag i)
.

Definition Ready : nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n run tag => allN (fun k => implies (ltN k n)
  (someN (fun fresh => Other (successor n) (AppendAt n run k) (AddLabel n tag fresh))))
.

Definition ReturnLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Ready n run tag) (Recover n run tag))))
.

Definition ReserveLaw : Prop :=
allN (fun n => allMap (fun run => allN (fun slots =>
  iffP (someMap (fun tag => both (Fits n slots tag) (Ready n run tag)))
    (leN (width n run) slots))))
.

Theorem seat_law : SeatLaw.
Proof.
  intros n slots. split.
  - intros [tag [fit [read ok]]].
    apply (proj1 (capacity_law n slots)).
    exists tag. split; [exact fit|]. apply (proj2 (label_law n tag)).
    intros i j hi hj same.
    specialize (ok i j hi hj) as a. specialize (ok j j hj hj) as b.
    unfold eqB, sameN in a,b. unfold eqN in same |- *.
    rewrite same, b, Nat.eqb_refl in a. symmetry in a. now apply Nat.eqb_eq.
  - intro h. exists (fun i => i). split.
    + intros i hi. unfold leN, ltN in *. lia.
    + exists sameN. intros i j _ _. reflexivity.
Qed.

Theorem chair_law : ChairLaw.
Proof.
  split.
  - intro bad. apply (proj1 (seat_law _ _)) in bad.
    vm_compute in bad. lia.
  - apply (proj2 (seat_law _ _)). vm_compute. lia.
Qed.

Theorem twin_law : TwinLaw.
Proof.
  intros n run i. unfold eqB, lit, twin, someN, both, ltN, neN, eqN, iffP.
  rewrite existsb_exists. split.
  - intros [k [hk e]]. apply in_seq in hk.
    apply andb_true_iff in e as [d s]. apply negb_true_iff, Nat.eqb_neq in d.
    apply Nat.eqb_eq in s. exists k. intuition lia.
  - intros [k [hk [d s]]]. exists k. split.
    + apply in_seq. lia.
    + apply andb_true_iff. split.
      * apply negb_true_iff, Nat.eqb_neq. exact d.
      * now apply Nat.eqb_eq.
Qed.

Lemma no_twin n run tag i j :
  Other n run tag -> i < n -> j < n -> tag i = tag j ->
  run i <> run j -> twin n run i = false.
Proof.
  intros [read ok] hi hj same diff.
  destruct (twin n run i) eqn:e; [|reflexivity].
  destruct (proj1 (twin_law _ _ _) e) as [k [hk [ik eq]]].
  unfold eqN in eq. assert (jk : j <> k) by congruence.
  pose proof (ok i k hi hk ik) as a. pose proof (ok j k hj hk jk) as b.
  unfold eqB, sameN in a,b.
  rewrite same, b, eq, Nat.eqb_refl in a. apply Nat.eqb_eq in a. congruence.
Qed.

Theorem bucket_law : BucketLaw.
Proof.
  intros n run tag. split.
  - intro h. apply (proj2 (recover_law _ _ _)).
    intros i j hi hj same. unfold eqN, Bucket, choose.
    destruct (Nat.eq_dec (run i) (run j)) as [equal|diff].
    + destruct (Nat.eq_dec i j) as [-> | ne]; [reflexivity|].
      assert (a : twin n run i = true).
      { apply (proj2 (twin_law _ _ _)). exists j. now repeat split. }
      assert (b : twin n run j = true).
      { apply (proj2 (twin_law _ _ _)). exists i.
        unfold both, neN, eqN. intuition congruence. }
      now rewrite a, b, equal.
    + rewrite (no_twin _ _ _ i j h hi hj same diff).
      now rewrite (no_twin _ _ _ j i h hj hi (eq_sym same) (not_eq_sym diff)).
  - intros [restore ok].
    exists (fun x y => match restore x, restore y with
                      | S a, S b => Nat.eqb a b
                      | _, _ => false end).
    intros i j hi hj ne. unfold eqB, sameN.
    pose proof (ok i hi) as a. pose proof (ok j hj) as b.
    unfold eqN in a,b. rewrite a,b. unfold Bucket, choose, successor, zero.
    destruct (Nat.eq_dec (run i) (run j)) as [eq|diff].
    + assert (u : twin n run i = true).
      { apply (proj2 (twin_law _ _ _)). exists j. now repeat split. }
      assert (v : twin n run j = true).
      { apply (proj2 (twin_law _ _ _)). exists i. unfold both, neN, eqN.
        unfold neN in ne. intuition congruence. }
      now rewrite u, v.
    + destruct (twin n run i), (twin n run j); try reflexivity;
        symmetry; now apply Nat.eqb_neq.
Qed.

(* Add one symbol to the front of a code and shift all earlier symbols. *)
Lemma pack_list (xs : list nat) :
  exists encode decode : nat -> nat,
    forall x, In x xs -> encode x < length xs /\ decode (encode x) = x.
Proof.
  induction xs as [|a xs ih].
  - exists (fun _ => 0), (fun _ => 0). intros x h. contradiction.
  - destruct ih as [send [read ok]].
    exists (fun x => if Nat.eq_dec x a then 0 else S (send x)),
           (fun i => match i with 0 => a | S k => read k end).
    intros x hx. destruct (Nat.eq_dec x a) as [->|diff].
    + cbn. intuition lia.
    + destruct hx as [e | hx]; [congruence|].
      destruct (ok x hx) as [bound right]. cbn. intuition lia.
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros n key slots. unfold width, leN.
  set (xs := nodup Nat.eq_dec (map key (seq 0 n))).
  split.
  - intros [tag [fit [restore ok]]].
    assert (sub : incl xs (map restore (seq 0 slots))).
    { intros a ha. apply nodup_In, in_map_iff in ha as [i [eq hi]].
      apply in_seq in hi. assert (bound : i < n) by lia.
      apply in_map_iff. exists (tag i). split.
      - rewrite <- eq. exact (ok i bound).
      - apply in_seq. pose proof (fit i bound) as lim. unfold ltN in lim. lia. }
    pose proof (NoDup_incl_length (NoDup_nodup Nat.eq_dec _) sub) as h.
    now rewrite length_map, length_seq in h.
  - intro lim. destruct (pack_list xs) as [send [read ok]].
    assert (seen : forall i, ltN i n -> In (key i) xs).
    { intros i hi. apply nodup_In, in_map. apply in_seq. unfold ltN in hi. lia. }
    exists (fun i => send (key i)). split.
    + intros i hi. specialize (ok _ (seen i hi)). unfold ltN. lia.
    + exists read. intros i hi. exact (proj2 (ok _ (seen i hi))).
Qed.

Theorem cost_law : CostLaw.
Proof.
  intros n run slots. split.
  - split.
    + intros [tag [fit ok]]. apply (proj1 (width_law _ _ _)).
      exists tag. split; [assumption|]. exact (proj1 (bucket_law _ _ _) ok).
    + intro lim. destruct (proj2 (width_law _ _ _) lim) as [tag [fit h]].
      exists tag. split; [assumption|]. exact (proj2 (bucket_law _ _ _) h).
  - split.
    + intros [tag [fit ok]]. apply (proj1 (width_law _ _ _)).
      exists tag. split; [assumption|]. apply (proj2 (recover_law _ _ _)).
      exact (proj1 (recognize_law _ _ _) ok).
    + intro lim. destruct (proj2 (width_law _ _ _) lim) as [tag [fit h]].
      exists tag. split; [assumption|]. apply (proj2 (recognize_law _ _ _)).
      exact (proj1 (recover_law _ _ _) h).
Qed.

Theorem return_law : ReturnLaw.
Proof.
  intros n run tag. split.
  - intro ready. apply (proj2 (recover_law _ _ _)).
    intros i j hi hj same.
    destruct (ready i hi) as [fresh [read ok]].
    unfold eqN in same |- *. unfold ltN in hi, hj.
    assert (a : i < S n) by lia. assert (b : j < S n) by lia.
    assert (di : i <> n) by lia. assert (dj : j <> n) by lia.
    pose proof (ok i n a (Nat.lt_succ_diag_r n) di) as u.
    pose proof (ok j n b (Nat.lt_succ_diag_r n) dj) as v.
    unfold eqB, AddLabel, AppendAt, choose, sameN in u,v.
    apply Nat.eqb_neq in di. apply Nat.eqb_neq in dj.
    rewrite di, Nat.eqb_refl, same, Nat.eqb_refl in u.
    rewrite dj, Nat.eqb_refl, u in v. symmetry in v.
    apply Nat.eqb_eq in v. exact (eq_sym v).
  - intros [restore good] k hk.
    exists (tag k), (fun a b => sameN (restore a) (restore b)).
    assert (each : forall i, ltN i (successor n) ->
        restore (AddLabel n tag (tag k) i) = AppendAt n run k i).
    { intros i hi. unfold AddLabel, AppendAt, choose, sameN.
      destruct (Nat.eqb_spec i n) as [e|e]; [apply (good k hk)|].
      apply good. unfold ltN, successor in *. lia. }
    intros i j hi hj _. unfold eqB. now rewrite (each i hi), (each j hj).
Qed.

Theorem reserve_law : ReserveLaw.
Proof.
  intros n run slots. split.
  - intros [tag [fit ok]]. apply (proj1 (width_law _ _ _)).
    exists tag. split; [assumption|]. exact (proj1 (return_law _ _ _) ok).
  - intro lim. destruct (proj2 (width_law _ _ _) lim) as [tag [fit h]].
    exists tag. split; [assumption|]. exact (proj2 (return_law _ _ _) h).
Qed.

Theorem roster_law : RosterLaw.
Proof.
  intros i. unfold both, implies, ltN, eqN, Demo, choose, below, addN, subN.
  split; intro h.
  - destruct (Nat.ltb_spec0 i seventeen); lia.
  - destruct (Nat.ltb_spec0 (seventeen+i) seventeen); lia.
Qed.

Theorem savings_law : SavingsLaw.
Proof.
  destruct (cost_law thirtyTwo Demo (power four)) as [off4 full4].
  split.
  - apply (proj2 off4). vm_compute. lia.
  - split.
    + intro h. apply (proj1 (proj1 (cost_law _ _ _))) in h. vm_compute in h. lia.
    + split.
      * intro h. apply (proj1 full4) in h. vm_compute in h. lia.
      * apply (proj2 (proj2 (cost_law _ _ _))). vm_compute. lia.
Qed.

Theorem alias_limit_law : AliasLimitLaw.
Proof.
  split.
  - exists (fun _ _ => false). intros i j _ _ ne.
    unfold eqB, sameN. symmetry. now apply Nat.eqb_neq.
  - intro h. pose proof (proj1 (recognize_law _ _ _) h 0 1) as bad.
    specialize (bad (Nat.lt_0_succ 1) (Nat.lt_succ_diag_r 1) eq_refl). discriminate bad.
Qed.
