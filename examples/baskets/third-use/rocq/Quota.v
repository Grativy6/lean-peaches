From Stdlib Require Import Arith NArith Lia List Bool.
Require Import RunNames Printer.

Definition someNote (p : (Tape -> nat) -> Prop) := exists f, p f.
Definition someReader (p : (nat -> nat -> nat -> bool) -> Prop) := exists f, p f.
Definition under (i cap : nat) := Nat.ltb i cap.
Definition sixteen := 16.
Definition twentySix := 26.
Definition twentySeven := 27.
Definition capacity (cap n : nat) := (S cap)^n.
Fixpoint atCell (cap state i : nat) {struct i} : nat :=
  match i with
  | 0 => state mod (S cap)
  | S j => atCell cap (state / (S cap)) j
  end.
Fixpoint compact (cap n : nat) (f : nat -> nat) : nat :=
  match n with
  | 0 => 0
  | S k => f 0 + (S cap) * compact cap k (fun i => f (S i))
  end.
Fixpoint probe (fuel : nat) (move : Step) (permit : ShowBit) (q i : nat) : nat :=
  match fuel with
  | 0 => 0
  | S k => if permit q i then 1 + probe k move permit (move q i) i else 0
  end.

Definition Ready : nat -> nat -> nat -> Step -> ShowBit -> Prop :=
fun n cap start move permit =>
  allTape (fun xs => implies (Within n cap xs)
    (allN (fun i => implies (ltN i n)
      (iffP (eqB (permit (printOn start move xs) i) lit)
        (ltN (countN xs i) cap)))))
.

Definition Cells : nat -> nat -> nat -> nat -> Step -> Prop :=
fun n cap m start move =>
  allTape (fun xs => implies (Within n cap xs) (ltN (printOn start move xs) m))
.

Definition Supports : nat -> nat -> nat -> Prop :=
fun n cap m =>
  someN (fun start => someStep (fun move => someShow (fun permit =>
    both (Ready n cap start move permit) (Cells n cap m start move))))
.

Definition Allow : nat -> ShowBit :=
fun cap state i => under (atCell cap state i) cap
.

Definition Advance : nat -> nat -> Step :=
fun n cap state i =>
  choose (Allow cap state i)
    (compact cap n (fun j =>
      choose (sameN j i) (successor (atCell cap state j)) (atCell cap state j)))
    state
.

Definition UsedBit : ShowBit :=
fun state i => sameN (atCell two state i) one
.

Definition OldBits : nat -> Tape -> nat :=
fun n xs => pack n (fun i => sameN (countN xs i) one)
.

Definition AddOn : nat -> nat -> Prop :=
fun n m =>
  someNote (fun note => someReader (fun check =>
    allTape (fun xs => implies (Within n two xs)
      (both (ltN (note xs) m)
        (allN (fun i => implies (ltN i n)
          (iffP (eqB (check (OldBits n xs) (note xs) i) lit)
            (ltN (countN xs i) two))))))))
.

Definition RadixLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun state =>
  implies (ltN state (capacity cap n))
    (eqN (compact cap n (atCell cap state)) state))))
.

Definition ProbeLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun start => allStep (fun move =>
  allShow (fun permit => implies (Ready n cap start move permit)
    (allTape (fun xs => implies (Within n cap xs)
      (allN (fun i => implies (ltN i n)
        (eqN (addN (countN xs i) (probe cap move permit (printOn start move xs) i))
          cap))))))))))
.

Definition PriceLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun m =>
  implies (Supports n cap m) (leN (capacity cap n) m))))
.

Definition BuildLaw : Prop :=
allN (fun n => allN (fun cap =>
  both (Ready n cap zero (Advance n cap) (Allow cap))
       (Cells n cap (capacity cap n) zero (Advance n cap))))
.

Definition CorrectLaw : Prop :=
allN (fun n => allN (fun cap => allTape (fun xs =>
  implies (Within n cap xs) (allN (fun i => implies (ltN i n)
    (eqN (atCell cap (printOn zero (Advance n cap) xs) i) (countN xs i)))))))
.

Definition HoldLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun state => allN (fun i =>
  implies (eqB (Allow cap state i) off) (eqN (Advance n cap state i) state)))))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun cap => allN (fun m =>
  iffP (Supports n cap m) (leN (capacity cap n) m))))
.

Definition TicketLaw : Prop :=
allN (fun n => RightPrint n zero (Advance n two) UsedBit)
.

Definition RetrofitLaw : Prop :=
allN (fun n => allN (fun m => iffP (AddOn n m) (leN (power n) m)))
.

Definition DeskLaw : Prop :=
both (Supports seventeen two (power twentySeven))
  (both (deny (Supports seventeen two (power twentySix)))
    (both (AddOn seventeen (power seventeen))
          (deny (AddOn seventeen (power sixteen)))))
.

Lemma encode (cap n : nat) (f : nat -> nat)
   (bound : forall i, i<n -> f i <= cap) :
   compact cap n f < capacity cap n /\
   forall i, i<n -> atCell cap (compact cap n f) i = f i.
Proof.
  revert f bound. induction n as [|n ih]; intros f bound.
  - split; [exact (Nat.lt_0_succ _)|intros;lia].
  - assert (hd : f 0 <= cap) by (apply bound;lia).
    assert (tail : forall i, i<n -> f (S i) <= cap) by (intros;apply bound;lia).
    destruct (ih (fun i => f (S i)) tail) as [p read].
    split.
    + unfold capacity in p |- *. rewrite Nat.pow_succ_r'.
      cbn [compact].
      pose proof (Nat.mul_le_mono_l _ _ (S cap) p) as t.
      rewrite Nat.mul_succ_r in t. lia.
    + intros [|i] hi; cbn [compact atCell].
      * symmetry. apply (Nat.mod_unique _ _ (compact cap n (fun j => f (S j))));lia.
      * assert (e : (f 0 + S cap * compact cap n (fun j => f (S j))) / S cap =
                   compact cap n (fun j => f (S j))).
        { symmetry. apply (Nat.div_unique _ _ _ (f 0));lia. }
        rewrite e. apply read. lia.
Qed.

Theorem radix_law : RadixLaw.
Proof.
  intros n. induction n as [|n ih];intros c q h.
  - change (q < 1) in h. change (0=q). lia.
  - unfold ltN, capacity in h. rewrite Nat.pow_succ_r' in h.
    pose proof (Nat.div_mod q (S c) ltac:(lia)) as dm.
    assert (half : q / S c < (S c)^n).
    { destruct (Nat.lt_ge_cases (q/S c) (S c ^ n)); [assumption|].
      pose proof (Nat.mul_le_mono_l _ _ (S c) H). lia. }
    unfold eqN. cbn [compact atCell].
    change (q mod S c + S c * compact c n (atCell c (q / S c)) = q).
    pose proof (ih c _ half) as e. unfold eqN in e. rewrite e. lia.
Qed.

Lemma append_ok (n cap i : nat) (xs : Tape) (h : Within n cap xs)
    (hi : i < n) (can : countN xs i < cap) : Within n cap (i::xs).
Proof.
  intro j. destruct (h j) as [cost ok].
  unfold countN,leN,implies,ltN,zero in cost,ok. unfold countN in can.
  unfold both,countN,leN,implies,ltN,zero. cbn [count_occ].
  destruct (Nat.eq_dec i j); subst; lia.
Qed.

Lemma count_by_probing (n cap start : nat) (move : Step) (permit : ShowBit)
    (ok : Ready n cap start move permit) (i : nat) (hi : i<n)
    (fuel : nat) (xs : Tape) (h : Within n cap xs)
    (enough : cap <= countN xs i + fuel) :
    countN xs i + probe fuel move permit (printOn start move xs) i = cap.
Proof.
  revert xs h enough. induction fuel as [|k ih]; intros xs h enough.
  - cbn [probe]. assert (countN xs i <= cap) by exact (proj1 (h i)). lia.
  - pose proof (ok xs h i hi) as test.
    unfold iffP,eqB,lit,ltN in test. cbn [probe].
    destruct (permit (printOn start move xs) i).
    + assert (go : Within n cap (i::xs)) by (apply append_ok;[exact h|exact hi|tauto]).
      assert (b : countN (i::xs) i = S (countN xs i)).
      { unfold countN. apply count_occ_cons_eq. reflexivity. }
      specialize (ih (i::xs) go ltac:(lia)). rewrite b in ih. cbn [printOn] in ih. lia.
    + assert (countN xs i <= cap) by exact (proj1 (h i)).
      assert (~ countN xs i < cap) by (intro e;apply test in e;discriminate). lia.
Qed.

Theorem probe_law : ProbeLaw.
Proof.
  intros n cap start move permit ok xs h i hi.
  exact (count_by_probing _ _ _ _ _ ok i hi cap xs h ltac:(lia)).
Qed.

Fixpoint spell (f : nat -> nat) (n : nat) : Tape :=
  match n with
  | 0 => nil
  | S k => repeat k (f k) ++ spell f k
  end.

Lemma spelled (f : nat -> nat) (n j : nat) :
   countN (spell f n) j = if j <? n then f j else 0.
Proof.
  unfold countN. induction n as [|n ih].
  - destruct (Nat.ltb_spec0 j 0); [lia|reflexivity].
  - cbn [spell]. rewrite count_occ_app,ih.
    destruct (Nat.eq_dec j n) as [e|e].
    + rewrite count_occ_repeat_eq by assumption. subst j.
      destruct (Nat.ltb_spec0 n n),(Nat.ltb_spec0 n (S n));lia.
    + rewrite count_occ_repeat_neq by assumption.
      destruct (Nat.ltb_spec0 j n),(Nat.ltb_spec0 j (S n));lia.
Qed.

Lemma word_exists (n cap : nat) (f : nat -> nat) (bound : forall i, i<n -> f i <= cap) :
    exists xs, Within n cap xs /\ forall j, j < n -> countN xs j = f j.
Proof.
  exists (spell f n). split.
  - intro j. unfold both,implies,ltN,leN,zero. rewrite spelled.
    destruct (Nat.ltb_spec0 j n); [pose proof (bound j l)|];lia.
  - intros j hj. rewrite spelled. destruct (Nat.ltb_spec0 j n); [reflexivity|lia].
Qed.

Lemma each_digit (k q i : nat) : atCell k q i <= k.
Proof.
  revert q. induction i as [|i ih]; intro q;cbn [atCell].
  - pose proof (Nat.mod_upper_bound q (S k) ltac:(lia)). lia.
  - apply ih.
Qed.

Lemma enough_states (r m : nat) (code : nat -> nat)
    (seen : forall j, j<r -> exists q, q<m /\ code q = j) : r <= m.
Proof.
  assert (sub : incl (seq 0 r) (map code (seq 0 m))).
  { intros j hj. apply in_seq in hj. destruct (seen j ltac:(lia)) as [q [hq e]].
    apply in_map_iff. exists q. split;[assumption|apply in_seq;lia]. }
  pose proof (NoDup_incl_length (seq_NoDup r 0) sub) as size.
  now rewrite length_map,!length_seq in size.
Qed.

Lemma compact_ext (n k : nat) (f g : nat -> nat) (h : forall i, i<n -> f i = g i) :
    compact k n f = compact k n g.
Proof.
  revert f g h. induction n as [|n ih];intros f g h; [reflexivity|].
  cbn [compact]. rewrite (h 0 ltac:(lia)).
  rewrite (ih (fun i => f (S i)) (fun i => g (S i))); [reflexivity|intros;apply h;lia].
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros n cap m [start [move [permit [ok size]]]].
  apply (enough_states _ _ (fun q => compact cap n (fun i => cap - probe cap move permit q i))).
  intros j hj.
  destruct (word_exists n cap (atCell cap j) (fun i _ => each_digit _ _ i)) as [xs [h w]].
  exists (printOn start move xs). split; [exact (size xs h)|].
  transitivity (compact cap n (atCell cap j)); [|exact (radix_law _ _ _ hj)].
  apply compact_ext. intros i hi.
  pose proof (probe_law n cap start move permit ok xs h i hi) as p.
  unfold eqN,addN in p. specialize (w i hi). lia.
Qed.

Theorem hold_law : HoldLaw.
Proof.
  intros n k q i no. change (Allow k q i=false) in no.
  unfold eqN,Advance,choose. rewrite no. reflexivity.
Qed.

Lemma update (n cap q i : nat) (can : atCell cap q i < cap) :
    Advance n cap q i = compact cap n (fun j =>
       atCell cap q j + if Nat.eq_dec i j then 1 else 0).
Proof.
  assert (yes : Allow cap q i = true) by (apply Nat.ltb_lt;assumption).
  unfold Advance,choose. rewrite yes.
  apply compact_ext. intros j _.
  unfold sameN,successor. destruct (Nat.eqb_spec j i), (Nat.eq_dec i j); subst; lia.
Qed.

Lemma correct (n cap : nat) (xs : Tape) (h : Within n cap xs) :
    printOn zero (Advance n cap) xs = compact cap n (countN xs).
Proof.
  induction xs as [|i xs ih].
  - transitivity (compact cap n (fun _ => 0)).
    + clear h. induction n as [|n ih]; [reflexivity|].
      cbn [compact]. change (0=compact cap n (fun _ => 0)) in ih.
      rewrite <- ih. rewrite Nat.mul_0_r. reflexivity.
    + apply compact_ext. intros. reflexivity.
  - pose proof (sub_tape _ _ _ _ h) as pre.
    pose proof (proj2 (encode cap n (countN xs) (fun j _ => proj1 (pre j)))) as read.
    assert (nxt : countN (i::xs) i = S (countN xs i))
      by (unfold countN;apply count_occ_cons_eq;reflexivity).
    assert (hi : i<n) by (apply (proj2 (h i));unfold ltN,zero;lia).
    assert (fit : countN (i::xs) i <= cap) by exact (proj1 (h i)).
    cbn [printOn]. rewrite (ih pre).
    rewrite update by (rewrite (read i hi); lia).
    apply compact_ext. intros j hj.
    rewrite (read j hj). unfold countN. cbn [count_occ].
    destruct (Nat.eq_dec i j); lia.
Qed.

Theorem correct_law : CorrectLaw.
Proof.
  intros n cap xs h i hi. unfold eqN. rewrite (correct n cap xs h).
  exact (proj2 (encode cap n (countN xs) (fun j _ => proj1 (h j))) i hi).
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n cap. split.
  - intros xs h i hi.
    unfold iffP,eqB,lit,ltN,Allow,under.
    rewrite (correct_law n cap xs h i hi). apply Nat.ltb_lt.
  - intros xs h. rewrite (correct _ _ xs h).
    exact (proj1 (encode cap n (countN xs) (fun j _ => proj1 (h j)))).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n cap m. split; [apply price_law|].
  intro le. destruct (build_law n cap) as [a b].
  exists zero,(Advance n cap),(Allow cap). split;[exact a|].
  intros xs h. exact (Nat.lt_le_trans _ _ _ (b xs h) le).
Qed.

Lemma earlier_count (n i : nat) (xs : Tape) (h : Within n two xs)
    (once : countN xs i = 1) :
    Within n two (older i xs) /\ countN (older i xs) i = 0.
Proof.
  induction xs as [|j xs ih]; [discriminate|].
  cbn [older]. destruct (Nat.eq_dec i j).
  - split; [exact (sub_tape _ _ _ _ h)|].
    unfold countN in *. rewrite count_occ_cons_eq in once by congruence. lia.
  - apply ih; [exact (sub_tape _ _ _ _ h)|].
    unfold countN in *. rewrite count_occ_cons_neq in once by congruence. assumption.
Qed.

Theorem ticket_law : TicketLaw.
Proof.
  intros n xs h i once.
  assert (hi : i<n) by (apply (proj2 (h i));unfold eqN,one in once;unfold ltN,zero;lia).
  destruct (earlier_count n i xs h once) as [e c].
  unfold diffB,UsedBit,sameN.
  rewrite (correct_law n two xs h i hi), (correct_law n two (older i xs) e i hi), once,c.
  discriminate.
Qed.

Theorem retrofit_law : RetrofitLaw.
Proof.
  intros n m. split.
  - intros [note [check rule]].
    set (base := pack n (fun _ => false)).
    apply (enough_states _ _ (fun q => pack n (fun i => negb (check base q i)))).
    intros j hj.
    set (goal := fun i => if digit j i then 2 else 0).
    assert (bound : forall i, i<n -> goal i <= 2).
    { intros i _. unfold goal. destruct (digit j i);lia. }
    destruct (word_exists n 2 goal bound) as [xs [h c]].
    destruct (rule xs h) as [cost test].
    assert (unseen : OldBits n xs = base).
    { apply pack_ext. intros i hi. unfold eqB,one,sameN.
      rewrite (c i hi). unfold goal. destruct (digit j i);reflexivity. }
    exists (note xs). split; [exact cost|].
    transitivity (pack n (digit j)); [|exact (number_law n j hj)].
    apply pack_ext. intros i hi.
    specialize (test i hi). unfold iffP,eqB,lit,ltN,two in test.
    rewrite unseen,(c i hi) in test. unfold goal in test.
    unfold eqB. destruct (digit j i), (check base (note xs) i);try reflexivity.
    + pose proof (proj1 test eq_refl);lia.
    + pose proof (proj2 test ltac:(lia));discriminate.
  - intro le.
    set (spent := fun xs i => Nat.eqb (countN xs i) 2).
    exists (fun xs => pack n (spent xs)), (fun _ q i => negb (digit q i)).
    intros xs h. split.
    + exact (Nat.lt_le_trans _ _ _ (proj1 (pack_law n (spent xs))) le).
    + intros i hi. unfold iffP,eqB,lit,ltN,two.
      rewrite (proj2 (pack_law n (spent xs)) i hi).
      unfold spent. assert (b : countN xs i <= 2) by exact (proj1 (h i)).
      rewrite negb_true_iff,Nat.eqb_neq. lia.
Qed.

Lemma compare_cost (c n b : nat) :
    leN (capacity c n) (power b) <->
    (N.of_nat (S c) ^ N.of_nat n ?= N.of_nat 2 ^ N.of_nat b)%N <> Gt.
Proof.
  unfold capacity, power, leN.
  rewrite <- Nat.compare_le_iff, Nat2N.inj_compare, !Nat2N.inj_pow.
  reflexivity.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - apply (proj2 (exact_law seventeen two (power twentySeven))).
    apply (proj2 (compare_cost two seventeen twentySeven)). vm_compute. discriminate.
  - split.
    + intro h.
      pose proof (proj1 (exact_law seventeen two (power twentySix)) h) as le.
      apply (proj1 (compare_cost two seventeen twentySix) le). vm_compute. reflexivity.
    + split.
      * exact (proj2 (retrofit_law seventeen (power seventeen)) (Nat.le_refl _)).
      * intro h. pose proof (proj1 (retrofit_law seventeen (power sixteen)) h) as le.
        apply (proj1 (compare_cost 1 seventeen sixteen) le). vm_compute. reflexivity.
Qed.
