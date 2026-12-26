From Stdlib Require Import Arith List Lia Bool.
Require Import RunNames.

Definition Tape := list nat.
Definition Step := nat -> nat -> nat.
Definition ShowBit := nat -> nat -> bool.
Definition Profile := nat -> bool.
Definition allTape (p : Tape -> Prop) := forall xs, p xs.
Definition someTape (p : Tape -> Prop) := exists xs, p xs.
Definition allStep (p : Step -> Prop) := forall f, p f.
Definition someStep (p : Step -> Prop) := exists f, p f.
Definition allShow (p : ShowBit -> Prop) := forall g, p g.
Definition someShow (p : ShowBit -> Prop) := exists g, p g.
Definition allProfile (p : Profile -> Prop) := forall t, p t.
Definition someN (p : nat -> Prop) := exists n, p n.
Definition countN (xs : Tape) (i : nat) := count_occ Nat.eq_dec xs i.
Definition diffB (a b : bool) := a <> b.
Definition emptyTape : Tape := nil.
Definition addItem (i : nat) (xs : Tape) := i::xs.
Fixpoint printOn (seed : nat) (step : Step) (xs : Tape) : nat :=
  match xs with
  | nil => seed
  | i::ys => step (printOn seed step ys) i
  end.
Fixpoint older (i : nat) (xs : Tape) : Tape :=
  match xs with
  | nil => nil
  | j::ys => if Nat.eq_dec i j then ys else older i ys
  end.
Definition asN (x : bool) : nat := if x then 1 else 0.
Fixpoint pack (n : nat) (f : Profile) : nat :=
  match n with
  | 0 => 0
  | S k => 2 * pack k (fun i => f (S i)) + asN (f 0)
  end.
Fixpoint digit (x i : nat) {struct i} : bool :=
  match i with
  | 0 => Nat.eqb (x mod 2) 1
  | S j => digit (x/2) j
  end.
Definition toggle (p : Profile) (i j : nat) := if Nat.eq_dec i j then negb (p j) else p j.

Definition Within : nat -> nat -> Tape -> Prop :=
fun n k xs => allN (fun i =>
  both (leN (countN xs i) k) (implies (ltN zero (countN xs i)) (ltN i n)))
.

Definition RightPrint : nat -> nat -> Step -> ShowBit -> Prop :=
fun n start step emit =>
  allTape (fun xs => implies (Within n two xs) (allN (fun i =>
    implies (eqN (countN xs i) one)
      (diffB (emit (printOn start step xs) i)
             (emit (printOn start step (older i xs)) i)))))
.

Definition Space : nat -> nat -> nat -> Step -> Prop :=
fun n m start step =>
  allTape (fun xs => implies (Within n two xs) (ltN (printOn start step xs) m))
.

Definition CanPrint : nat -> nat -> Prop :=
fun n m => someN (fun start => someStep (fun step => someShow (fun emit =>
  both (RightPrint n start step emit) (Space n m start step))))
.

Definition Target : nat -> Profile -> Profile -> Prop :=
fun n a b => allN (fun i => implies (ltN i n) (eqB (a i) (b i)))
.

Definition Realize : nat -> nat -> Step -> ShowBit -> Profile -> Prop :=
fun n start step emit target =>
  someTape (fun xs => both (Within n one xs)
    (Target n (emit (printOn start step xs)) target))
.

Definition Switch : nat -> Step :=
fun n state i => pack n (toggle (digit state) i)
.

Definition SteerLaw : Prop :=
allN (fun n => allN (fun start => allStep (fun step => allShow (fun emit =>
  implies (RightPrint n start step emit)
    (allProfile (fun target => Realize n start step emit target))))))
.

Definition PackLaw : Prop :=
allN (fun n => allProfile (fun target =>
  both (ltN (pack n target) (power n))
    (Target n (digit (pack n target)) target)))
.

Definition NumberLaw : Prop :=
allN (fun n => allN (fun v => implies (ltN v (power n))
  (eqN (pack n (digit v)) v)))
.

Definition PriceLaw : Prop :=
allN (fun n => allN (fun m => allN (fun start => allStep (fun step =>
  allShow (fun emit => implies (RightPrint n start step emit)
    (implies (Space n m start step) (leN (power n) m)))))))
.

Definition BuildLaw : Prop :=
allN (fun n =>
  both (RightPrint n zero (Switch n) digit)
       (Space n (power n) zero (Switch n)))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun m => iffP (CanPrint n m) (leN (power n) m)))
.

Definition BitLaw : Prop :=
allN (fun n => allN (fun b => iffP (CanPrint n (power b)) (leN n b)))
.

Definition DeskLaw : Prop :=
both (CanPrint seventeen (power seventeen))
  (deny (CanPrint seventeen (power (addN (addN five five) six))))
.

Lemma quotient (q t : nat) (b : t < 2) : (2*q+t)/2 = q /\ (2*q+t) mod 2 = t.
Proof.
  assert (e : q=(2*q+t)/2) by (apply (Nat.div_unique _ _ _ t);lia).
  pose proof (Nat.div_mod (2*q+t) 2 ltac:(lia)). lia.
Qed.

Theorem pack_law : PackLaw.
Proof.
  intro n. induction n as [|n ih].
  - intro f. split; [exact (Nat.lt_0_succ 0)|intros i hi; unfold ltN in hi;lia].
  - intro f.
    destruct (ih (fun i => f (S i))) as [lt read].
    assert (bit : asN (f 0) < 2) by (unfold asN;destruct (f 0);lia).
    split.
    + unfold ltN,power in lt |- *. cbn [pack]. rewrite Nat.pow_succ_r by lia. lia.
    + intros i hi. unfold ltN in hi. unfold eqB. cbn [pack].
      destruct (quotient (pack n (fun i => f (S i))) _ bit) as [q r].
      destruct i as [|i].
      * cbn [digit]. rewrite r. unfold asN. now destruct (f 0).
      * cbn [digit]. rewrite q. exact (read i ltac:(unfold ltN;lia)).
Qed.

Theorem number_law : NumberLaw.
Proof.
  intro n. induction n as [|n ih].
  - intros v h. change (v<1) in h. change (0=v). lia.
  - intros v h. unfold ltN,power in h. rewrite Nat.pow_succ_r in h by lia.
    unfold eqN. cbn [pack].
    assert (div : v=2*(v/2)+ v mod 2) by (apply Nat.div_mod;lia).
    assert (r : v mod 2 < 2) by (apply Nat.mod_upper_bound;lia).
    assert (tail : pack n (digit (v/2)) = v/2).
    { apply ih. unfold ltN,power. lia. }
    change (2 * pack n (digit (v/2)) + asN (Nat.eqb (v mod 2) 1) = v).
    rewrite tail. unfold asN. destruct (Nat.eqb_spec (v mod 2) 1); lia.
Qed.

Lemma pack_ext (n : nat) (p q : Profile) (e : Target n p q) :
  pack n p = pack n q.
Proof.
  revert p q e. induction n as [|n ih]; intros p q e; [reflexivity|].
  cbn [pack].
  rewrite (e 0 (Nat.lt_0_succ n)).
  rewrite (ih (fun i => p (S i)) (fun i => q (S i))).
  - reflexivity.
  - intros i hi. apply e. unfold ltN in *. lia.
Qed.

Lemma sub_tape (n k i : nat) (xs : Tape) (h : Within n k (i::xs)) : Within n k xs.
Proof.
  intro j. destruct (h j) as [a b]. unfold countN,leN,implies,ltN,zero in a,b.
  unfold both,countN,leN,implies,ltN,zero. cbn [count_occ] in *.
  destruct (Nat.eq_dec i j); lia.
Qed.

Lemma clean_size (n : nat) (xs : Tape) (h : Within n 1 xs) : length xs <= n.
Proof.
  assert (unique : NoDup xs).
  { apply (proj2 (NoDup_count_occ Nat.eq_dec xs)). intro i. exact (proj1 (h i)). }
  assert (sub : incl xs (seq 0 n)).
  { intros i mem. apply in_seq.
    pose proof (proj1 (count_occ_In Nat.eq_dec xs i) mem) as e.
    assert (i<n) by exact (proj2 (h i) e). lia. }
  pose proof (NoDup_incl_length unique sub). now rewrite length_seq in H.
Qed.

Lemma twice (n : nat) (xs : Tape) (h : Within n 1 xs) : Within n 2 xs.
Proof.
  intro i. destruct (h i) as [a b].
  split; [unfold leN in *;lia|exact b].
Qed.

Lemma fresh (n i : nat) (xs : Tape) (h : Within n 1 xs) (hi : i < n)
    (notYet : countN xs i = 0) : Within n 1 (i::xs).
Proof.
  intro j. destruct (h j) as [a b].
  unfold countN,leN,implies,ltN,zero in a,b. unfold countN in notYet.
  unfold both,countN,leN,implies,ltN,zero. cbn [count_occ].
  destruct (Nat.eq_dec i j); subst; lia.
Qed.

Definition Held (start : nat) (step : Step) (emit : ShowBit)
    (target : Profile) (xs : Tape) :=
  forall i, countN xs i = 1 -> emit (printOn start step xs) i = target i.

Lemma stable_next (n start : nat) (step : Step) (emit : ShowBit)
    (xs : Tape) (i j : nat) (right : RightPrint n start step emit)
    (h : Within n 1 xs) (f : Within n 1 (i::xs)) (seen : countN xs j = 1)
    (ne : j <> i) :
    emit (printOn start step (i::xs)) j = emit (printOn start step xs) j.
Proof.
  pose proof (right xs (twice n xs h) j seen) as x.
  assert (c : countN (i::xs) j = 1).
  { unfold countN. rewrite count_occ_cons_neq; [exact seen|congruence]. }
  pose proof (right _ (twice _ _ f) j c) as y.
  unfold diffB in x,y. cbn [older] in y. destruct (Nat.eq_dec j i); [contradiction|].
  destruct (emit (printOn start step (i::xs)) j),
           (emit (printOn start step xs) j),
           (emit (printOn start step (older j xs)) j); congruence.
Qed.

Lemma plant (n start : nat) (step : Step) (emit : ShowBit)
    (target : Profile) (xs : Tape) (i : nat)
    (right : RightPrint n start step emit) (h : Within n 1 xs)
    (held : Held start step emit target xs) (hi : i < n)
    (wrong : emit (printOn start step xs) i <> target i) :
    Within n 1 (i::xs) /\ Held start step emit target (i::xs).
Proof.
  assert (unseen : countN xs i = 0).
  { assert (c : countN xs i <= 1) by exact (proj1 (h i)).
    assert (countN xs i <> 1) by (intro e; exact (wrong (held i e))). lia. }
  pose proof (fresh n i xs h hi unseen) as f. split; [exact f|].
  intros j now. destruct (Nat.eq_dec j i) as [e|ne].
  - subst j. pose proof (right _ (twice _ _ f) i now) as opposite.
    unfold diffB in opposite. cbn [older] in opposite.
    destruct (Nat.eq_dec i i); [|contradiction].
    destruct (emit (printOn start step (i::xs)) i), (emit (printOn start step xs) i),
      (target i); congruence.
  - assert (c : countN xs j = 1).
    { unfold countN in now. rewrite count_occ_cons_neq in now; [exact now|congruence]. }
    rewrite (stable_next _ _ _ _ _ _ _ right h f c ne). exact (held j c).
Qed.

Lemma find_step (n : nat) (p q : Profile) :
    Target n p q \/ exists i, i < n /\ p i <> q i.
Proof.
  induction n as [|n ih].
  - left. intros i hi. unfold ltN in hi. lia.
  - destruct ih as [all|[i [hi ne]]].
    + destruct (Bool.bool_dec (p n) (q n)) as [e|ne].
      * left. intros j hj. unfold ltN in hj.
        destruct (Nat.eq_dec j n); [subst;exact e|apply all;unfold ltN;lia].
      * right. exists n. split; [lia|exact ne].
    + right. exists i. split; [lia|exact ne].
Qed.

Theorem steer_law : SteerLaw.
Proof.
  intros n start step emit right target.
  assert (grow : forall fuel xs, Within n 1 xs ->
           Held start step emit target xs -> n < length xs + fuel ->
           Realize n start step emit target).
  { induction fuel as [|fuel ih]; intros xs h held size.
    - pose proof (clean_size n xs h). lia.
    - destruct (find_step n (emit (printOn start step xs)) target) as [ok|[i [hi wrong]]].
      + exists xs. now split.
      + destruct (plant _ _ _ _ _ _ _ right h held hi wrong) as [freshTape stay].
        apply (ih (i::xs) freshTape stay). cbn [length]. lia. }
  apply (grow (S n) nil).
  - intro i. change (0 <= 1 /\ (0 < 0 -> i < n)). lia.
  - intros i h. discriminate.
  - cbn [length]. lia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros n m start step emit right bounded.
  set (signature := fun q => pack n (emit q)).
  assert (inclu : incl (seq 0 (power n)) (map signature (seq 0 m))).
  { intros i hi. apply in_seq in hi.
    assert (size : i < power n) by lia.
    destruct (steer_law n start step emit right (digit i)) as [xs [clean target]].
    apply in_map_iff. exists (printOn start step xs).
    split.
    - unfold signature. rewrite (pack_ext _ _ _ target). exact (number_law _ _ size).
    - apply in_seq. pose proof (bounded xs (twice _ _ clean)) as fit.
      unfold ltN in fit. lia. }
  pose proof (NoDup_incl_length (seq_NoDup (power n) 0) inclu) as count.
  rewrite length_map, !length_seq in count. exact count.
Qed.

Theorem bit_step (n q j i : nat) (hi : i < n) :
    digit (Switch n q j) i = if Nat.eq_dec j i then negb (digit q i) else digit q i.
Proof. exact (proj2 (pack_law n (toggle (digit q) j)) i hi). Qed.

Theorem build_law : BuildLaw.
Proof.
  intro n. split.
  - intros xs h i once.
    assert (hi : i < n).
    { apply (proj2 (h i)). unfold eqN,one in once. unfold ltN,zero. lia. }
    unfold diffB. unfold eqN,one in once.
    induction xs as [|j xs ih].
    + discriminate.
    + cbn [printOn older]. rewrite (bit_step n _ j i hi).
      destruct (Nat.eq_dec j i) as [e|ne].
      * subst j. destruct (Nat.eq_dec i i); [|contradiction].
        destruct (digit (printOn zero (Switch n) xs) i); discriminate.
      * destruct (Nat.eq_dec i j); [congruence|].
        unfold countN in once. rewrite count_occ_cons_neq in once by assumption.
        apply ih; [exact (sub_tape _ _ _ _ h)| exact once].
  - intros xs _. destruct xs as [|i xs].
    + change (0 < 2^n). pose proof (Nat.pow_nonzero 2 n ltac:(lia)). lia.
    + exact (proj1 (pack_law n (toggle (digit (printOn zero (Switch n) xs)) i))).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n m. split.
  - intros [q [step [emit [h bounded]]]]. exact (price_law n m q step emit h bounded).
  - intro enough. exists zero,(Switch n),digit.
    split; [exact (proj1 (build_law n))|].
    intros xs h. exact (Nat.lt_le_trans _ _ _ (proj2 (build_law n) xs h) enough).
Qed.

Theorem bit_law : BitLaw.
Proof.
  intros n b. pose proof (exact_law n (power b)) as step. unfold iffP in step |- *. rewrite step. unfold leN,power.
  symmetry. apply Nat.pow_le_mono_r_iff. lia.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - apply (proj2 (bit_law _ _)). apply Nat.le_refl.
  - intro h. pose proof (proj1 (bit_law _ _) h) as bad.
    change (17<=16) in bad. lia.
Qed.
