From Stdlib Require Import Arith List Bool Lia.
Require Import RunNames Printer Overlap.

Definition Sheet := nat -> nat -> nat.
Definition allSheet (p : Sheet -> Prop) := forall r, p r.
Definition someSheet (p : Sheet -> Prop) := exists r, p r.
Definition timesN (i j : nat) := i*j.
Definition trits (n : nat) := 3^n.
Fixpoint encode (n : nat) (a b : Profile) : nat :=
  match n with
  | 0 => 0
  | S k => 3*encode k a b + asN (a k) + 2*asN (b k)
  end.
Definition nodeA (mask : nat) (l r : Plan) :=
  askA (fun x => negb (digit mask (pack 3 x))) (fun b => if b then r else l).
Definition nodeB (mask : nat) (l r : Plan) :=
  askB (fun x => negb (digit mask (pack 3 x))) (fun b => if b then r else l).
Definition pick (i a b c : nat) := if Nat.eqb i 0 then a else if Nat.eqb i 1 then b else c.
Definition leftSheet (q i : nat) :=
  match q with
  | 0 => pick i 4 4 4
  | 3 => pick i 1 1 1
  | 5 => pick i 0 1 5
  | 11 => pick i 0 0 3
  | 15 => pick i 5 6 7
  | 17 => pick i 0 2 6
  | 19 => pick i 2 2 2
  | 27 => pick i 0 0 0
  | _ => 0 end.
Definition rightSheet (q i : nat) :=
  match q with
  | 0 => pick i 0 1 2
  | 3 => pick i 0 4 6
  | 5 => pick i 2 2 2
  | 11 => pick i 0 4 0
  | 15 => pick i 0 0 0
  | 17 => pick i 1 1 1
  | 19 => pick i 0 4 5
  | 27 => pick i 3 5 6
  | _ => 0 end.

Definition OnPath : nat -> Plan -> nat -> nat -> nat -> Prop :=
fun n t q a b => both (both (ltN a (power n)) (ltN b (power n)))
  (both (eqB (clear n (digit a) (digit b)) lit)
    (eqN (path t (digit a) (digit b)) q))
.

Definition Listed : nat -> Plan -> nat -> Sheet -> Sheet -> nat -> Prop :=
fun n t m f g q => both
  (allN (fun i => implies (ltN i m) (OnPath n t q (f q i) (g q i))))
  (allN (fun i => allN (fun j => implies (ltN i m) (implies (ltN j m)
    (implies (eqN (f q i) (f q j)) (implies (eqN (g q i) (g q j)) (eqN i j)))))))
.

Definition Guaranteed : nat -> Plan -> nat -> Sheet -> Sheet -> Prop :=
fun n t m f g => allProfile (fun a => allProfile (fun b => implies (eqB (clear n a b) lit)
  (Listed n t m f g (path t a b))))
.

Definition ExistsFloor : nat -> nat -> Prop :=
fun n m => somePlan (fun t => someSheet (fun f => someSheet (fun g =>
  both (Correct n t) (Guaranteed n t m f g))))
.

Definition FitLaw : Prop :=
allN (fun n => allProfile (fun a => allProfile (fun b =>
  implies (eqB (clear n a b) lit) (ltN (encode n a b) (trits n)))))
.

Definition SeparateLaw : Prop :=
allN (fun n => allProfile (fun a => allProfile (fun b => allProfile (fun c => allProfile (fun d =>
  implies (eqB (clear n a b) lit) (implies (eqB (clear n c d) lit)
    (implies (eqN (encode n a b) (encode n c d)) (both (Target n a c) (Target n b d)))))))))
.

Definition CeilingLaw : Prop :=
allN (fun n => allN (fun m => implies (ExistsFloor n m)
  (leN (timesN (power n) m) (trits n))))
.

Definition Tree : Plan :=
(nodeA 16
  (nodeB 15
    (leaf lit)
    (leaf off))
  (nodeB 6
    (nodeB 2
      (nodeA 101
        (nodeA 32
          (leaf off)
          (leaf lit))
        (leaf off))
      (nodeA 99
        (nodeA 35
          (leaf lit)
          (leaf off))
        (leaf off)))
    (nodeA 15
      (nodeA 6
        (nodeA 2
          (nodeB 81
            (leaf lit)
            (leaf off))
          (nodeB 49
            (leaf lit)
            (leaf off)))
        (nodeB 17
          (leaf lit)
          (nodeA 1
            (leaf lit)
            (leaf off))))
      (nodeB 112
        (leaf off)
        (nodeB 9
          (nodeB 1
            (leaf lit)
            (leaf off))
          (leaf off))))))
.

Definition DepthLaw : Prop :=
eqN (depth Tree) six
.

Definition VerdictLaw : Prop :=
Correct three Tree
.

Definition ThreeLaw : Prop :=
Guaranteed three Tree three leftSheet rightSheet
.

Definition TightLaw : Prop :=
both (ExistsFloor three three) (deny (ExistsFloor three four))
.

Theorem fit_law : FitLaw.
Proof.
  intros n a b ok. unfold eqB,lit in ok. unfold ltN,trits.
  induction n as [|k ih];[exact (Nat.lt_0_succ 0)|].
  cbn [clear] in ok. apply andb_true_iff in ok. destruct ok as [h e].
  specialize (ih h). cbn [encode]. rewrite Nat.pow_succ_r by lia.
  destruct (a k),(b k);cbn [asN];first [lia|discriminate].
Qed.

Theorem separate_law : SeparateLaw.
Proof.
  intros n a b c d h k e. unfold eqB,lit in h,k. unfold eqN in e.
  induction n as [|n ih].
  - split;intros i l;unfold ltN in l;lia.
  - cbn [clear] in h,k. apply andb_true_iff in h,k.
    destruct h as [p q]. destruct k as [r s]. cbn [encode] in e.
    assert (bits : encode n a b=encode n c d /\ a n=c n /\ b n=d n).
    { destruct (a n),(b n),(c n),(d n);cbn [asN] in e;try discriminate;
        repeat split;first [reflexivity|lia]. }
    destruct bits as [e' [x y]]. destruct (ih p r e') as [ac bd].
    split;intros i hi;destruct (Nat.eq_dec i n) as [u|u];try (subst i;assumption).
    + apply ac. unfold ltN in *. lia.
    + apply bd. unfold ltN in *. lia.
Qed.

Lemma number_match n i j (hi : ltN i (power n)) (hj : ltN j (power n))
    (e : Target n (digit i) (digit j)) : i=j.
Proof.
  exact (eq_trans (eq_sym (number_law _ _ hi))
    (eq_trans (pack_agree _ _ _ e) (number_law _ _ hj))).
Qed.

Theorem ceiling_law : CeilingLaw.
Proof.
  intros n m [t [f [g [valid guarantee]]]].
  destruct (Nat.eq_dec m 0) as [z|ne].
  - subst. unfold leN,timesN. lia.
  - set (q := fun k => path t (digit k) (invert (digit k))).
    set (A := fun i => f (q (i/m)) (i mod m)).
    set (B := fun i => g (q (i/m)) (i mod m)).
    set (tag := fun i => encode n (digit (A i)) (digit (B i))).
    assert (on : forall i, OnPath n t (q (i/m)) (A i) (B i)).
    { intro i. exact (proj1 (guarantee _ _ (summary_law n (digit (i/m)))) _ (Nat.mod_upper_bound _ _ ne)). }
    apply (proj1 (capacity_law _ _)). exists tag. split.
    + intros i _. exact (fit_law _ _ _ (proj1 (proj2 (on i)))).
    + apply (proj2 (label_law _ _)).
      intros i j hi hj same. unfold ltN,timesN in hi,hj.
      destruct (on i) as [[xi yi] [p u]]. destruct (on j) as [[xj yj] [r v]].
      destruct (separate_law _ _ _ _ _ p r same) as [h k].
      pose proof (number_match _ _ _ xi xj h) as a.
      pose proof (number_match _ _ _ yi yj k) as b.
      assert (w : q (i/m)=q (j/m)).
      { rewrite <- u,a,b. exact v. }
      assert (s : i/m=j/m).
      { apply (distinct_law n t valid); [| |exact w];unfold ltN;
          apply Nat.Div0.div_lt_upper_bound;nia. }
      unfold A in a. unfold B in b. rewrite w in a,b.
      pose proof (proj2 (guarantee _ _ (summary_law n (digit (j/m)))) _ _
         (Nat.mod_upper_bound _ _ ne) (Nat.mod_upper_bound _ _ ne) a b) as rem.
      unfold eqN in rem |- *. pose proof (Nat.div_mod i m ne) as div.
      rewrite rem,s in div. rewrite div at 1. symmetry. apply Nat.div_mod. exact ne.
Qed.

Theorem depth_law : DepthLaw.
Proof. reflexivity. Qed.

Definition localRead (t : Plan) := forall a b c d : Profile,
    pack three a=pack three c -> pack three b=pack three d ->
    outcome t a b=outcome t c d /\ path t a b=path t c d.

Lemma base x : localRead (leaf x).
Proof. intros a b c d e f. split;reflexivity. Qed.

Lemma atA m l r (p : localRead l) (q : localRead r) : localRead (nodeA m l r).
Proof.
  intros a b c d e f. unfold three in e. unfold nodeA. cbn [outcome path].
  rewrite e. destruct (negb (digit m (pack 3 c))).
  - destruct (q _ _ _ _ e f) as [u v]. now rewrite u,v.
  - destruct (p _ _ _ _ e f) as [u v]. now rewrite u,v.
Qed.

Lemma atB m l r (p : localRead l) (q : localRead r) : localRead (nodeB m l r).
Proof.
  intros a b c d e f. unfold three in f. unfold nodeB. cbn [outcome path].
  rewrite f. destruct (negb (digit m (pack 3 d))).
  - destruct (q _ _ _ _ e f) as [u v]. now rewrite u,v.
  - destruct (p _ _ _ _ e f) as [u v]. now rewrite u,v.
Qed.

Lemma stable : localRead Tree.
Proof.
  unfold Tree. repeat first [apply base|apply atA|apply atB].
Qed.

Lemma same_clear a b n (h : n<=three) :
    clear n (digit (pack three a)) (digit (pack three b)) = clear n a b.
Proof.
  induction n as [|n ih]; [reflexivity|].
  cbn [clear]. rewrite ih by lia.
  rewrite (proj2 (pack_law _ a) n h),(proj2 (pack_law _ b) n h). reflexivity.
Qed.

Definition catalog (q : nat) := existsb (Nat.eqb q) (0::3::5::11::15::17::19::27::nil).

Lemma one_of_eight n (h : n < power three) :
    n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7.
Proof. change (n<8) in h. lia. Qed.

Lemma grid i j (a : i<power three) (b : j<power three) :
    outcome Tree (digit i) (digit j) = clear three (digit i) (digit j) /\
    catalog (path Tree (digit i) (digit j)) = clear three (digit i) (digit j).
Proof.
  destruct (one_of_eight i a) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
    destruct (one_of_eight j b) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
    split; reflexivity.
Qed.

Theorem verdict_law : VerdictLaw.
Proof.
  intros a b.
  pose proof (proj1 (pack_law three a)) as aa.
  pose proof (proj1 (pack_law three b)) as bb.
  pose proof (stable _ _ _ _ (number_law _ _ aa) (number_law _ _ bb)) as h.
  exact (eq_trans (eq_sym (proj1 h)) (eq_trans (proj1 (grid _ _ aa bb))
    (same_clear a b _ (Nat.le_refl _)))).
Qed.

Lemma choices i (h : ltN i three) : i=0 \/ i=1 \/ i=2.
Proof. change (i<3) in h. lia. Qed.

Lemma allowed q (h : catalog q=true) :
  q=0 \/ q=3 \/ q=5 \/ q=11 \/ q=15 \/ q=17 \/ q=19 \/ q=27.
Proof.
  unfold catalog in h. apply existsb_exists in h. destruct h as [k [m e]].
  apply Nat.eqb_eq in e. subst k. cbn [In] in m. intuition congruence.
Qed.

Lemma lookup q (h : catalog q=true) : Listed three Tree three leftSheet rightSheet q.
Proof.
  split.
  - intros i hi. destruct (choices i hi) as [->|[->| ->]];
      destruct (allowed _ h) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
      unfold OnPath,both,ltN,eqB,eqN;repeat split;vm_compute;lia.
  - intros i j hi hj. unfold implies,eqN.
    destruct (choices i hi) as [->|[->| ->]];
      destruct (choices j hj) as [->|[->| ->]];
      destruct (allowed _ h) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
      vm_compute;intuition discriminate.
Qed.

Theorem three_law : ThreeLaw.
Proof.
  intros a b ok. apply lookup.
  pose proof (proj1 (pack_law three a)) as aa.
  pose proof (proj1 (pack_law three b)) as bb.
  pose proof (stable _ _ _ _ (number_law _ _ aa) (number_law _ _ bb)) as h.
  rewrite <- (proj2 h),(proj2 (grid _ _ aa bb)),(same_clear a b _ (Nat.le_refl _)).
  exact ok.
Qed.

Theorem tight_law : TightLaw.
Proof.
  split.
  - exists Tree,leftSheet,rightSheet. exact (conj verdict_law three_law).
  - intro h. pose proof (ceiling_law three four h) as b. change (32<=27) in b. lia.
Qed.
