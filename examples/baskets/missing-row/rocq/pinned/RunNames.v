From Stdlib Require Import Arith Lia Bool List.

Definition zero := 0.
Definition one := 1.
Definition two := 2.
Definition three := 3.
Definition four := 4.
Definition five := 5.
Definition seventeen := 17.
Definition off := false.
Definition lit := true.
Definition eqN (i j : nat) := i = j.
Definition neN (i j : nat) := i <> j.
Definition ltN (i j : nat) := i < j.
Definition leN (i j : nat) := i <= j.
Definition sameN (i j : nat) := Nat.eqb i j.
Definition power (b : nat) := Nat.pow 2 b.
Definition eqB (a b : bool) := a = b.
Definition notB (a : bool) := negb a.
Definition andB (a b : bool) := andb a b.
Definition orB (a b : bool) := orb a b.
Definition choose (a : bool) := fun x y : nat => if a then x else y.
Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition deny (p : Prop) := ~ p.
Definition implies (p q : Prop) := p -> q.
Definition allB (p : bool -> Prop) := forall b, p b.
Definition allN (p : nat -> Prop) := forall i, p i.
Definition allMap (p : (nat -> nat) -> Prop) := forall f, p f.
Definition someMap (p : (nat -> nat) -> Prop) := exists f, p f.
Definition allSide (p : (bool -> nat) -> Prop) := forall f, p f.
Definition someSide (p : (bool -> nat) -> Prop) := exists f, p f.
Definition someRead (p : (nat -> bool) -> Prop) := exists f, p f.
Definition someCompare (p : (nat -> nat -> bool) -> Prop) := exists f, p f.
Definition someJoin (p : (nat -> nat -> nat) -> Prop) := exists f, p f.
Definition six := 6.
Definition sixtyFour := 64.
Definition successor (i : nat) := S i.
Definition addN (i j : nat) := i + j.

Definition SideReads : (bool -> nat) -> Prop :=
fun code =>
  someRead (fun read => allB (fun reused => eqB (read (code reused)) reused))
.

Definition PairLaw : Prop :=
allSide (fun code =>
  iffP (SideReads code) (neN (code off) (code lit)))
.

Definition PairCostLaw : Prop :=
allN (fun count =>
  iffP (someSide (fun code => both (allB (fun b => ltN (code b) count))
    (SideReads code))) (leN two count))
.

Definition CopyLaw : Prop :=
allSide (fun code => allMap (fun post =>
  implies (eqN (code off) (code lit))
    (deny (SideReads (fun reused => post (code reused))))))
.

Definition Separate : nat -> (nat -> nat) -> Prop :=
fun n tag =>
  allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (implies (eqN (tag i) (tag j)) (eqN i j)))))
.

Definition Fits : nat -> nat -> (nat -> nat) -> Prop :=
fun n slots tag => allN (fun i => implies (ltN i n) (ltN (tag i) slots))
.

Definition Exact : nat -> (nat -> nat) -> Prop :=
fun n tag =>
  someCompare (fun compare => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (eqB (compare (tag i) (tag j)) (sameN i j))))))
.

Definition CanLabel : nat -> nat -> Prop :=
fun n slots => someMap (fun tag => both (Fits n slots tag) (Exact n tag))
.

Definition LabelLaw : Prop :=
allN (fun n => allMap (fun tag => iffP (Exact n tag) (Separate n tag)))
.

Definition CapacityLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (CanLabel n slots) (leN n slots)))
.

Definition BitsLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (CanLabel n (power b)) (leN n (power b))))
.

Definition SeventeenLaw : Prop :=
both (CanLabel seventeen (power five)) (deny (CanLabel seventeen (power four)))
.

Definition StatusLaw : Prop :=
both (CanLabel three (power two)) (deny (CanLabel three (power one)))
.

Definition Original : bool -> nat -> nat :=
fun agree trails => choose agree trails one
.

Definition Decide : bool -> nat -> bool -> bool -> nat :=
fun agree trails reused apart =>
  choose (orB (notB agree) (sameN trails one)) one
    (choose reused (choose apart zero one)
      (choose (andB apart (sameN trails two)) two zero))
.

Definition CountLaw : Prop :=
allB (fun agree => allN (fun trails => allB (fun reused => allB (fun apart =>
  iffP (eqN (Decide agree trails reused apart) two)
    (both (eqN (Original agree trails) two)
          (both (eqB reused off) (eqB apart lit)))))))
.

Definition ReuseLaw : Prop :=
allB (fun agree => allN (fun trails =>
  eqN (Decide agree trails lit off) one))
.

Definition OpenLaw : Prop :=
both (eqN (Decide lit two off off) zero)
  (eqN (Decide lit two lit lit) zero)
.

Definition BoundLaw : Prop :=
allB (fun actual => allB (fun reused => allB (fun apart =>
  implies (implies (eqB reused lit) (eqB actual lit))
    (implies (implies (eqB apart lit) (eqB actual off))
      (both (implies (eqN (Decide lit two reused apart) one) (eqB actual lit))
            (implies (eqN (Decide lit two reused apart) two) (eqB actual off)))))))
.

Definition FalseSplitLaw : Prop :=
both (eqN (Original lit two) two)
  (both (eqN (Decide lit two lit off) one) (eqN (Decide lit two off lit) two))
.

Definition NoSplit : (nat -> nat) -> (nat -> nat) -> Prop :=
fun run tag =>
  allN (fun i => allN (fun j => implies (eqN (run i) (run j)) (eqN (tag i) (tag j))))
.

Definition Faithful : (nat -> nat) -> (nat -> nat) -> Prop :=
fun run tag =>
  allN (fun i => allN (fun j => iffP (eqN (run i) (run j)) (eqN (tag i) (tag j))))
.

Definition EvidenceLaw : Prop :=
allMap (fun run => allMap (fun tag =>
  iffP (Faithful run tag) (both (NoSplit run tag) (NoSplit tag run))))
.

Definition CatchLaw : Prop :=
allMap (fun run => allMap (fun tag =>
  iffP (NoSplit run tag)
    (allN (fun i => allN (fun j =>
      implies (eqN (run i) (run j)) (eqB (sameN (tag i) (tag j)) lit))))))
.

Definition AlwaysLaw : Prop :=
both (NoSplit (fun i => i) (fun _i => zero))
  (deny (Faithful (fun i => i) (fun _i => zero)))
.

Definition AliasLaw : Prop :=
both (Faithful (fun _i => zero) (fun _i => zero))
  (both (eqB (sameN zero one) off)
    (deny (NoSplit (fun _i => zero) (fun i => i))))
.

Definition SideExampleLaw : Prop :=
both (SideReads (fun reused => choose reused one zero))
  (deny (SideReads (fun _b => zero)))
.

Definition NoMerge : nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n run tag =>
  allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (eqN (tag i) (tag j)) (eqN (run i) (run j))))))
.

Definition Recover : nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n run tag =>
  someMap (fun f => allN (fun i => implies (ltN i n) (eqN (f (tag i)) (run i))))
.

Definition Recognize : nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n run tag =>
  someCompare (fun read => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (eqB (read (tag i) (tag j)) (sameN (run i) (run j)))))))
.

Definition RecoverLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Recover n run tag) (NoMerge n run tag))))
.

Definition RecognizeLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Recognize n run tag) (NoMerge n run tag))))
.

Definition Refines : nat -> (nat -> nat) -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n truth seen extra =>
  allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (eqN (seen i) (seen j))
      (implies (eqN (extra i) (extra j)) (eqN (truth i) (truth j)))))))
.

Definition Solves : nat -> (nat -> nat) -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n truth seen extra =>
  someJoin (fun read => allN (fun i => implies (ltN i n)
    (eqN (read (seen i) (extra i)) (truth i))))
.

Definition RefinementLaw : Prop :=
allN (fun n => allMap (fun truth => allMap (fun seen => allMap (fun extra =>
  iffP (Solves n truth seen extra) (Refines n truth seen extra)))))
.

Definition BinaryLaw : Prop :=
allN (fun n => allMap (fun truth => allMap (fun seen =>
  implies (Fits n two truth)
    (both (iffP (Solves n truth seen (fun _i => zero)) (NoMerge n truth seen))
          (someMap (fun e => both (Fits n two e) (Solves n truth seen e)))))))
.

Definition RadixLaw : Prop :=
both (eqN (power zero) one)
  (allN (fun b => eqN (power (successor b)) (addN (power b) (power b))))
.

Definition SixLaw : Prop :=
eqN (power six) sixtyFour
.

Theorem pair_law : PairLaw.
Proof.
  intro code. split.
  - intros [read h] e.
    pose proof (h true) as x. pose proof (h false) as y.
    unfold eqN,off,lit in e. unfold eqB in x,y. congruence.
  - intro ne. exists (fun t => Nat.eqb t (code true)).
    intros [|]; unfold eqB; [apply Nat.eqb_refl |apply Nat.eqb_neq; exact ne].
Qed.

Theorem pair_cost_law : PairCostLaw.
Proof.
  intro count. split.
  - intros [f [fits reads]]. pose proof (proj1 (pair_law f) reads) as ne.
    pose proof (fits false) as a. pose proof (fits true) as b.
    unfold neN,off,lit in ne. unfold ltN in a,b. unfold leN,two. lia.
  - intro h. unfold leN,two in h.
    exists (fun b : bool => if b then 1 else 0). split.
    + intros [|]; unfold ltN; lia.
    + apply (proj2 (pair_law _)). unfold neN,off,lit. discriminate.
Qed.

Theorem copy_law : CopyLaw.
Proof.
  intros code post e h. apply (proj1 (pair_law _) h).
  unfold eqN in e. now rewrite e.
Qed.

Theorem label_law : LabelLaw.
Proof.
  intros n tag. split.
  - intros [read h] i j hi hj same.
    pose proof (h i i hi hi) as a. pose proof (h i j hi hj) as b.
    unfold sameN,eqB in a,b. unfold eqN in same. unfold eqN.
    rewrite Nat.eqb_refl in a. rewrite <- same, a in b.
    symmetry in b. now apply Nat.eqb_eq.
  - intro h. exists sameN. intros i j hi hj.
    unfold eqB, sameN. destruct (Nat.eqb_spec i j) as [same|different].
    + subst. apply Nat.eqb_refl.
    + apply Nat.eqb_neq. intro e. apply different. exact (h i j hi hj e).
Qed.

Lemma distinct (n : nat) (f : nat -> nat) (h : Separate n f) (xs : list nat)
    (range : forall i, In i xs -> i < n) (nodup : NoDup xs) : NoDup (map f xs).
Proof.
  induction nodup as [|x t fresh _ ih].
  - constructor.
  - cbn. constructor.
    + intro e. apply in_map_iff in e. destruct e as [i [eq mem]].
      assert (i=x) by exact (h i x (range i (or_intror mem)) (range x (or_introl eq_refl)) eq).
      subst. contradiction.
    + apply ih. intros i hi. apply range. now right.
Qed.

Theorem capacity_law : CapacityLaw.
Proof.
  intros n slots. split.
  - intros [tag [fits h]].
    assert (bounded : forall i, In i (seq 0 n) -> i < n)
      by (intros i hi; apply in_seq in hi; lia).
    pose proof (distinct n tag (proj1 (label_law _ _) h) (seq 0 n) bounded (seq_NoDup n 0)) as uniq.
    assert (included : incl (map tag (seq 0 n)) (seq 0 slots)).
    { intros y hy. apply in_map_iff in hy. destruct hy as [i [e hi]].
      subst y. apply in_seq. pose proof (fits i (bounded i hi)) as lim. unfold ltN in lim. lia. }
    pose proof (NoDup_incl_length uniq included) as bound.
    rewrite length_map, !length_seq in bound. exact bound.
  - intro le. exists (fun i => i). split.
    + intros i bound. exact (Nat.lt_le_trans i n slots bound le).
    + apply (proj2 (label_law _ _)). intros i j _ _ e. exact e.
Qed.

Theorem bits_law : BitsLaw.
Proof. intros n b. exact (capacity_law n (power b)). Qed.

Theorem seventeen_law : SeventeenLaw.
Proof.
  split.
  - apply (proj2 (bits_law _ _)). change (17 <= 32). lia.
  - intro h. pose proof (proj1 (bits_law _ _) h) as e. change (17 <= 16) in e. lia.
Qed.

Theorem status_law : StatusLaw.
Proof.
  split.
  - apply (proj2 (bits_law _ _)). change (3 <= 4). lia.
  - intro h. pose proof (proj1 (bits_law _ _) h) as e. change (3 <= 2) in e. lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intros agree trails reused apart.
  unfold iffP, both, eqB, eqN, Decide, Original, off, lit, two, one, zero,
    choose, sameN, orB, notB, andB.
  destruct (Nat.eqb_spec trails 1), (Nat.eqb_spec trails 2);
    destruct agree,reused,apart; cbn; intuition congruence.
Qed.

Theorem reuse_law : ReuseLaw.
Proof.
  intros agree trails. unfold Decide,choose,lit,off.
  destruct (orB (notB agree) (sameN trails one)); reflexivity.
Qed.

Theorem open_law : OpenLaw.
Proof. split; reflexivity. Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros actual reused apart. unfold implies, both, eqB, eqN, Decide, choose,
    orB, notB, andB, sameN, one, two, zero, lit, off.
  destruct actual,reused,apart; cbn; intuition congruence.
Qed.

Theorem false_split_law : FalseSplitLaw.
Proof. split; [reflexivity|split;reflexivity]. Qed.

Theorem evidence_law : EvidenceLaw.
Proof.
  intros run tag. split.
  - intro h. split; intros i j; [exact (proj1 (h i j))|exact (proj2 (h i j))].
  - intros [a b] i j. exact (conj (a i j) (b i j)).
Qed.

Theorem catch_law : CatchLaw.
Proof.
  intros run tag. unfold NoSplit,allN,implies,eqN,eqB,sameN,lit.
  split; intros h i j e; [apply Nat.eqb_eq | apply Nat.eqb_eq]; now apply h.
Qed.

Theorem always_law : AlwaysLaw.
Proof.
  split; [intros i j _; reflexivity|].
  intro h. pose proof (proj2 (h 0 1) eq_refl) as bad. discriminate.
Qed.

Theorem alias_law : AliasLaw.
Proof.
  split; [intros i j; now split|]. split; [reflexivity|].
  intro h. pose proof (h 0 1 eq_refl) as bad. discriminate.
Qed.

Theorem side_example_law : SideExampleLaw.
Proof.
  split.
  - apply (proj2 (pair_law _)). unfold neN,choose,off,lit. discriminate.
  - intro h. exact (proj1 (pair_law _) h eq_refl).
Qed.

Theorem refinement_law : RefinementLaw.
Proof.
  intros n truth seen extra. split.
  - intros [read h] i j hi hj s e. unfold eqN in s,e |- *.
    pose proof (h i hi) as a. pose proof (h j hj) as b.
    unfold eqN in a,b. congruence.
  - intro h. induction n as [|n ih].
    + exists (fun _ _ => 0). intros i hi. unfold ltN in hi. lia.
    + assert (smaller : Refines n truth seen extra).
      { intros i j hi hj. apply h; unfold ltN in *; lia. }
      destruct (ih smaller) as [read ok].
      exists (fun a b => if Nat.eqb a (seen n) && Nat.eqb b (extra n)
                         then truth n else read a b).
      intros i hi. unfold ltN in hi.
      destruct (Nat.eqb_spec (seen i) (seen n)) as [s|s].
      * destruct (Nat.eqb_spec (extra i) (extra n)) as [e|e].
        -- exact (h n i (Nat.lt_succ_diag_r n) hi (eq_sym s) (eq_sym e)).
        -- apply ok. unfold ltN. assert (i<>n) by congruence. lia.
      * apply ok. unfold ltN. assert (i<>n) by congruence. lia.
Qed.

Lemma fixed_view (n : nat) (truth seen : nat -> nat) :
    Solves n truth seen (fun _ => zero) <-> NoMerge n truth seen.
Proof.
  split.
  - intros h i j hi hj e. exact (proj1 (refinement_law n truth seen _) h i j hi hj e eq_refl).
  - intro h. apply (proj2 (refinement_law n truth seen _)).
    intros i j hi hj e _. exact (h i j hi hj e).
Qed.

Theorem binary_law : BinaryLaw.
Proof.
  intros n truth seen bit. split; [apply fixed_view|].
  exists truth. split; [exact bit|]. exists (fun _ e => e). intros i _. reflexivity.
Qed.

Theorem recover_law : RecoverLaw.
Proof.
  intros n run tag. split.
  - intros [read h]. apply (proj1 (fixed_view n run tag)).
    exists (fun a _ => read a). exact h.
  - intro good. destruct (proj2 (fixed_view n run tag) good) as [read h].
    exists (fun a => read a zero). exact h.
Qed.

Theorem recognize_law : RecognizeLaw.
Proof.
  intros n run tag. split.
  - intros [read h] i j hi hj same. unfold eqN in same |- *.
    pose proof (h i i hi hi) as a. pose proof (h i j hi hj) as b.
    unfold eqB,sameN in a,b. rewrite Nat.eqb_refl in a. rewrite <- same,a in b.
    apply Nat.eqb_eq. symmetry. exact b.
  - intro h. destruct (proj1 (iff_sym (recover_law n run tag)) h) as [resolve eq].
    exists (fun x y => sameN (resolve x) (resolve y)). intros i j hi hj.
    unfold eqB. pose proof (eq i hi) as a. pose proof (eq j hj) as b.
    unfold eqN in a,b. now rewrite a,b.
Qed.

Theorem radix_law : RadixLaw.
Proof.
  split; [reflexivity|]. intro b.
  unfold eqN,power,successor,addN. rewrite Nat.pow_succ_r by lia. lia.
Qed.

Theorem six_law : SixLaw.
Proof. reflexivity. Qed.
