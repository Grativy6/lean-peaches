From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired CompleteTable Keep Roof Fingerprint.

Definition Plan := nat -> nat -> bool.
Definition allPlan (p : Plan -> Prop) := forall m,p m.
Definition somePlan (p : Plan -> Prop) := exists m,p m.
Definition testLT (i j : nat) := i <? j.
Definition parity (i : nat) := i mod 2.
Fixpoint total (n : nat) (f : nat -> nat) : nat :=
  match n with 0 => 0 | S k => total k f + f k end.

Definition Drop : Plan -> nat -> nat -> Prop :=
fun m i j => eqB (m i j) lit
.

Definition Fit : nat -> Plan -> Prop :=
fun n m => allN (fun i => allN (fun j => implies (Drop m i j)
  (both (ltN i n) (both (ltN j n) (neN i j)))))
.

Definition Absent : Plan -> nat -> nat -> nat -> Prop :=
fun m i a b => either (both (eqN i a) (Drop m i b))
  (both (eqN i b) (Drop m i a))
.

Definition LooksSame : Plan -> nat -> Plan -> nat -> Prop :=
fun m i p j => allN (fun a => allN (fun b =>
  iffP (Absent m i a b) (Absent p j a b)))
.

Definition Full : Plan -> nat -> Prop :=
fun m i => allN (fun j => deny (Drop m i j))
.

Definition Covered : nat -> Plan -> Prop :=
fun n m => allN (fun i => implies (ltN i n)
  (someN (fun j => both (ltN j n) (both (neN i j) (LooksSame m i m j)))))
.

Definition Matching : Plan -> Prop :=
fun m => allN (fun i => allN (fun j => implies (Drop m i j)
  (both (Drop m j i) (allN (fun k => implies (Drop m i k) (eqN j k))))))
.

Definition Company : nat -> Plan -> Prop :=
fun n m => allN (fun i => implies (ltN i n) (implies (Full m i)
  (someN (fun j => both (ltN j n) (both (neN i j) (Full m j))))))
.

Definition Saved : nat -> Plan -> nat -> nat :=
fun n m i => total n (fun j => mark (m i j))
.

Definition Savings : nat -> Plan -> nat :=
fun n m => total n (Saved n m)
.

Definition Feasible : nat -> nat -> Prop :=
fun n s => somePlan (fun m =>
  both (Fit n m) (both (Covered n m) (eqN (Savings n m) s)))
.

Definition LegalCount : nat -> nat -> Prop :=
fun n s => both (leN s n) (both (eqN (parity s) zero) (neN (successor s) n))
.

Definition Block : nat -> Plan :=
fun s i j => andB (andB (testLT i s) (testLT j s))
  (andB (notB (sameN i j)) (sameN (half i) (half j)))
.

Definition Best : nat -> nat :=
fun n => choose (sameN (parity n) zero) n (subN n three)
.

Definition Turn : nat -> bool -> nat -> nat :=
fun n b i => choose b
  (choose (testLT (successor i) n) (successor i) zero)
  (choose (sameN i zero) (subN n one) (subN i one))
.

Definition Around : nat -> bool -> Plan :=
fun n b i j => andB (testLT i n) (sameN j (Turn n b i))
.

Definition SpareLaw : Prop :=
allN (fun n => allPlan (fun m => allB (fun b => allN (fun i => allN (fun j =>
  implies (leN three n) (implies (Fit n m) (implies (Drop m i j)
    (Spare n (Policy n i b) (flip (atIndex i) j)))))))))
.

Definition CollisionLaw : Prop :=
allPlan (fun m => allN (fun i => allPlan (fun p => allN (fun j =>
  implies (neN i j) (implies (LooksSame m i p j)
    (allN (fun k => implies (Drop m i k) (both (eqN k j) (Drop p j i)))))))))
.

Definition PriceLaw : Prop :=
allN (fun n => allPlan (fun m => allN (fun i => allPlan (fun p => allN (fun j =>
  implies (neN i j) (implies (LooksSame m i p j) (leN (Saved n m i) one)))))))
.

Definition CharacterLaw : Prop :=
allN (fun n => allPlan (fun m => implies (Fit n m)
  (iffP (Covered n m) (both (Matching m) (Company n m)))))
.

Definition EvenLaw : Prop :=
allN (fun n => allPlan (fun m => implies (Fit n m) (implies (Covered n m)
  (eqN (parity (Savings n m)) zero))))
.

Definition LimitLaw : Prop :=
allN (fun n => allPlan (fun m => implies (Fit n m) (implies (Covered n m)
  (LegalCount n (Savings n m)))))
.

Definition BuildLaw : Prop :=
allN (fun n => allN (fun s => implies (LegalCount n s)
  (both (Fit n (Block s)) (both (Covered n (Block s)) (eqN (Savings n (Block s)) s)))))
.

Definition SpectrumLaw : Prop :=
allN (fun n => allN (fun s => iffP (Feasible n s) (LegalCount n s)))
.

Definition BestLaw : Prop :=
allN (fun n => implies (leN two n)
  (both (Feasible n (Best n)) (allN (fun s => implies (Feasible n s) (leN s (Best n))))))
.

Definition OddLaw : Prop :=
allN (fun k => eqN (Best (addN (double k) three)) (double k))
.

Definition RingLaw : Prop :=
allN (fun n => allB (fun b => implies (leN three n)
  (both (Fit n (Around n b)) (allN (fun i => implies (ltN i n)
    (eqN (Saved n (Around n b) i) one))))))
.

Definition HiddenLaw : Prop :=
allN (fun n => allB (fun b => allN (fun i =>
  implies (leN three n) (implies (ltN i n)
    (both (ltN (Turn n b i) n) (both (neN i (Turn n b i))
      (LooksSame (Around n b) i (Around n (notB b)) (Turn n b i))))))))
.

Definition VisibleLaw : Prop :=
allN (fun n => allB (fun b => allN (fun i => allN (fun j =>
  implies (leN three n) (implies (ltN i n) (implies (ltN j n)
    (implies (LooksSame (Around n b) i (Around n b) j) (eqN i j))))))))
.

Theorem spare_law : SpareLaw.
Proof.
  intros n m b i j hn f d.
  destruct (f _ _ d) as [hi [hj _]].
  apply (proj2 (star_law n i b (Nat.le_trans 2 3 n ltac:(lia) hn) hi _)).
  exact (along _ _ _ hj).
Qed.

Theorem collision_law : CollisionLaw.
Proof.
  intros m i p j ne e k d.
  destruct (proj1 (e i k) (or_introl (conj eq_refl d))) as [[a _]|[a b]].
  - exact (False_rect _ (ne (eq_sym a))).
  - split;[exact (eq_sym a)|exact b].
Qed.

Lemma slot_cost (m : Plan) i j (unit : forall x,Drop m i x -> x=j) n :
  Saved n m i=if j <? n then mark (m i j) else 0.
Proof.
  unfold Saved. induction n as [|k ih].
  - rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l j)). reflexivity.
  - cbn [total]. rewrite ih.
    destruct (Nat.eq_dec k j) as [e|e].
    + subst k. rewrite Nat.ltb_irrefl.
      rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r j)). reflexivity.
    + assert (z : mark (m i k)=0).
      { unfold mark. destruct (m i k) eqn:d;[exact (False_rect _ (e (unit _ d)))|reflexivity]. }
      rewrite z. destruct (Nat.ltb_spec0 j k), (Nat.ltb_spec0 j (S k));lia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros n m i p j ne e.
  rewrite (slot_cost m i j (fun x d => proj1 (collision_law _ _ _ _ ne e x d)) n).
  unfold leN,one,mark. destruct (j <? n),(m i j);lia.
Qed.

Lemma star_choice (m : Plan) (i n : nat) :
    (exists j,j<n /\ Drop m i j) \/ (forall j,j<n -> ~Drop m i j).
Proof.
  induction n as [|k ih].
  - right. intros j l. lia.
  - destruct ih as [[j [a b]]|f].
    + left. exists j. split; [lia|exact b].
    + destruct (m i k) eqn:d.
      * left. exists k. split; [lia|exact d].
      * right. intros j h e. destruct (Nat.eq_dec j k) as [u|u].
        -- subst j. unfold Drop,eqB,lit in e. congruence.
        -- exact (f j ltac:(lia) e).
Qed.

Lemma row_split n m (h : Fit n m) i : (exists j,Drop m i j) \/ Full m i.
Proof.
  destruct (star_choice m i n) as [[k [_ d]]|r].
  - left. now exists k.
  - right. intros j d. exact (r _ (proj1 (proj2 (h _ _ d))) d).
Qed.

Lemma returning n m (f : Fit n m) (c : Covered n m) : Matching m.
Proof.
  intros i j d. destruct (c _ (proj1 (f _ _ d))) as [k [_ [ne e]]].
  destruct (collision_law m i m k ne e j d) as [jh r].
  unfold eqN in jh. subst k. split;[assumption|].
  intros x y. exact (eq_sym (proj1 (collision_law m i m j ne e x y))).
Qed.

Lemma pair_exchange m (r : Matching m) i j (d : Drop m i j) a b :
    Absent m i a b -> Absent m j a b.
Proof.
  destruct (r _ _ d) as [e u].
  intros [[h z]|[h z]];unfold eqN in h.
  - subst a. right. exact (conj (u _ z) e).
  - subst b. left. exact (conj (u _ z) e).
Qed.

Lemma invisible m i (f : Full m i) a b : ~Absent m i a b.
Proof. intros [[_ d]|[_ d]];exact (f _ d). Qed.

Theorem character_law : CharacterLaw.
Proof.
  intros n m h. split.
  - intro c. split;[exact (returning _ _ h c)|].
    intros i hi fi. destruct (c _ hi) as [j [hj [ne e]]].
    exists j. split;[assumption|]. split;[assumption|].
    intros k d. exact (invisible _ _ fi j k (proj2 (e j k) (or_introl (conj eq_refl d)))).
  - intros [r g] i hi.
    destruct (row_split n m h i) as [[j d]|fi].
    + exists j. split;[exact (proj1 (proj2 (h _ _ d)))|].
      split;[exact (proj2 (proj2 (h _ _ d)))|]. intros a b. split.
      * exact (pair_exchange _ r _ _ d a b).
      * exact (pair_exchange _ r _ _ (proj1 (r _ _ d)) a b).
    + destruct (g i hi fi) as [j [hj [ne fj]]].
      exists j. split;[assumption|]. split;[assumption|].
      intros a b. split;intro q;exfalso.
      * exact (invisible _ _ fi _ _ q).
      * exact (invisible _ _ fj _ _ q).
Qed.

Lemma tsum_ext n f g (e : forall k,k<n -> f k=g k) : total n f=total n g.
Proof.
  induction n as [|k ih];[reflexivity|].
  cbn [total]. rewrite ih by (intros;apply e;lia).
  rewrite e by lia. reflexivity.
Qed.

Lemma tsum_plus n f g : total n (fun k => f k+g k) = total n f + total n g.
Proof. induction n;cbn [total];lia. Qed.

Lemma extra n m :
  Savings (S n) m = Savings n m +
    total n (fun i => mark (m i n)) + Saved (S n) m n.
Proof.
  unfold Savings at 1. cbn [total].
  change (total n (fun i => Saved n m i+mark (m i n))+Saved (S n) m n= Savings n m + total n (fun i => mark (m i n)) + Saved (S n) m n).
  rewrite tsum_plus. reflexivity.
Qed.

Lemma same_in_out m (r : Matching m) n :
    total n (fun i => mark (m i n))=Saved n m n.
Proof.
  apply tsum_ext. intros i _.
  assert (a : m i n=true -> m n i=true) by exact (fun d => proj1 (r _ _ d)).
  assert (b : m n i=true -> m i n=true) by exact (fun d => proj1 (r _ _ d)).
  change (mark (m i n)=mark (m n i)).
  destruct (m i n) eqn:l,(m n i) eqn:k;try reflexivity.
  - specialize (a eq_refl). discriminate.
  - specialize (b eq_refl). discriminate.
Qed.

Lemma twice m k (h : Fit k m) (r : Matching m) n : exists z,Savings n m=z+z.
Proof.
  induction n as [|n [z e]].
  - exists 0. reflexivity.
  - assert (b : m n n=false).
    { destruct (m n n) eqn:v;[|reflexivity].
      exact (False_rect _ ((proj2 (proj2 (h _ _ v))) eq_refl)). }
    exists (z+Saved n m n).
    rewrite extra,e,(same_in_out _ r).
    replace (Saved (S n) m n) with (Saved n m n) by
      (unfold Saved;cbn [total];rewrite b;unfold mark;lia).
    lia.
Qed.

Theorem even_law : EvenLaw.
Proof.
  intros n m h c. destruct (twice m n h (returning _ _ h c) n) as [z e].
  unfold eqN,parity,zero. rewrite e.
  replace (z+z) with (z*2) by lia. apply Nat.Div0.mod_mul.
Qed.

Lemma count_empty m i (f : Full m i) n : Saved n m i=0.
Proof.
  unfold Saved. induction n as [|n e];[reflexivity|].
  cbn [total]. rewrite e. destruct (m i n) eqn:h;[exact (False_rect _ (f _ h))|reflexivity].
Qed.

Lemma count_one n m (h : Fit n m) (r : Matching m) i j (d : Drop m i j) : Saved n m i=1.
Proof.
  rewrite (slot_cost _ _ j (fun k z => eq_sym (proj2 (r _ _ d) k z)) n).
  rewrite (proj2 (Nat.ltb_lt _ _) (proj1 (proj2 (h _ _ d)))).
  unfold mark. unfold Drop,eqB,lit in d. now rewrite d.
Qed.

Lemma tally n f (b : forall i, i<n -> f i<=1) :
    total n f=n \/ ((exists i,i<n /\ f i=0) /\ total n f<n).
Proof.
  induction n as [|n ih];[left;reflexivity|].
  pose proof (b n ltac:(lia)).
  specialize (ih (fun i hi => b i ltac:(lia))).
  cbn [total]. destruct ih as [e|[[i [hi z]] l]].
  - destruct (Nat.eq_dec (f n) 1);[left;lia|].
    right. split;[exists n;lia|lia].
  - right. split;[exists i;lia|lia].
Qed.

Lemma one_gap n f i (hi : i<n) (b : forall k,k<n -> f k<=1)
    (u : f i=0) : total n f+1<=n.
Proof.
  induction n as [|n ih];[lia|]. cbn [total].
  assert (bn : forall k,k<n -> f k<=1) by (intros;apply b;lia).
  pose proof (b n ltac:(lia)).
  destruct (Nat.eq_dec i n) as [a|a].
  - subst i. destruct (tally n f bn) as [e|[_ e]];lia.
  - specialize (ih ltac:(lia) bn). lia.
Qed.

Lemma two_gaps n f i j (hi : i<n) (hj : j<n) (ne : i<>j) (b : forall k,k<n -> f k<=1)
    (u : f i=0) (v : f j=0) : total n f+2<=n.
Proof.
  induction n as [|n ih];[lia|]. cbn [total].
  assert (bn : forall k,k<n -> f k<=1) by (intros;apply b;lia).
  pose proof (b n ltac:(lia)).
  destruct (Nat.eq_dec i n) as [l|l].
  - subst i. pose proof (one_gap n f j ltac:(lia) bn v). lia.
  - destruct (Nat.eq_dec j n) as [q|q].
    + subst j. pose proof (one_gap n f i ltac:(lia) bn u). lia.
    + specialize (ih ltac:(lia) ltac:(lia) bn). lia.
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros n m f c.
  assert (b : forall k,k<n -> Saved n m k<=1).
  { intros i hi. destruct (c i hi) as [j [_ [ne e]]]. exact (price_law n m i m j ne e). }
  split;[|split;[exact (even_law _ _ f c)|]].
  - unfold Savings,leN. destruct (tally n _ b) as [h|[_ h]];lia.
  - unfold Savings,neN,successor.
    destruct (tally n _ b) as [h|[[i [hi z]] a]];[lia|].
    assert (e : Full m i).
    { intros j d. pose proof (count_one _ _ f (returning _ _ f c) _ _ d). lia. }
    destruct (proj2 (proj1 (character_law _ _ f) c) i hi e) as [j [hj [ne g]]].
    pose proof (two_gaps n _ i j hi hj ne b z (count_empty _ _ g n)). lia.
Qed.

Lemma block_iff s i j : Drop (Block s) i j <-> i<s /\ j<s /\ i<>j /\ i/2=j/2.
Proof.
  unfold Drop,Block,eqB,lit,andB,testLT,sameN,notB,half.
  rewrite !Bool.andb_true_iff,!Nat.ltb_lt,Bool.negb_true_iff,Nat.eqb_neq,Nat.eqb_eq. tauto.
Qed.

Lemma halves x : x=x/2+x/2+x mod 2 /\ x mod 2<2.
Proof.
  pose proof (Nat.div_mod x 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia.
Qed.

Lemma block_mate s i (p : s mod 2=0) (h : i<s) : exists j,Drop (Block s) i j.
Proof.
  pose proof (halves s). pose proof (halves i).
  destruct (Nat.eq_dec (i mod 2) 0) as [e|e].
  - exists (i+1). apply block_iff. pose proof (halves (i+1)). lia.
  - exists (i-1). apply block_iff. pose proof (halves (i-1)). lia.
Qed.

Lemma block_sym s : Matching (Block s).
Proof.
  intros i j d. apply block_iff in d.
  split; [apply block_iff;lia|].
  intros k b. apply block_iff in b. unfold eqN.
  pose proof (halves i). pose proof (halves j). pose proof (halves k). lia.
Qed.

Lemma prefix_min n s :
  total n (fun i => if i <? s then 1 else 0)=Nat.min n s.
Proof.
  induction n as [|k ih];[reflexivity|].
  cbn [total]. rewrite ih. destruct (Nat.ltb_spec0 k s);lia.
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n s [hs [hp hn]].
  change (s<=n) in hs. change (s mod 2=0) in hp. change (S s<>n) in hn.
  assert (v : Fit n (Block s)).
  { intros i j d. apply block_iff in d. unfold both,ltN,neN. lia. }
  assert (endrow : forall k,s<=k -> Full (Block s) k).
  { intros k e j d. apply block_iff in d. lia. }
  split;[assumption|]. split.
  - apply (proj2 (character_law _ _ v)). split;[apply block_sym|].
    intros i hi no. change (i<n) in hi.
    assert (x : s<=i).
    { destruct (lt_dec i s) as [l|l];[|lia].
      destruct (block_mate _ _ hp l) as [j d]. exact (False_rect _ (no _ d)). }
    destruct (Nat.eq_dec i s).
    + exists (s+1). unfold both,ltN,neN. split;[lia|]. split;[lia|apply endrow;lia].
    + exists s. unfold both,ltN,neN. split;[lia|]. split;[lia|apply endrow;lia].
  - unfold eqN,Savings. transitivity (total n (fun i => if i <? s then 1 else 0)).
    + apply tsum_ext. intros k hk. destruct (Nat.ltb_spec0 k s) as [e|e].
      * destruct (block_mate _ _ hp e) as [j d].
        exact (count_one _ _ v (block_sym s) _ _ d).
      * exact (count_empty _ _ (endrow k ltac:(lia)) n).
    + rewrite prefix_min. lia.
Qed.

Theorem spectrum_law : SpectrumLaw.
Proof.
  intros n s. split.
  - intros [m [h [c e]]]. unfold eqN in e. rewrite <-e. exact (limit_law _ _ h c).
  - intro ok. exists (Block s). exact (build_law _ _ ok).
Qed.

Theorem best_law : BestLaw.
Proof.
  intros n h. change (2<=n) in h.
  pose proof (halves n). pose proof (halves (n-3)).
  split.
  - apply (proj2 (spectrum_law _ _)).
    unfold LegalCount,both,eqN,leN,neN,Best,choose,sameN,parity,zero,successor,subN,three.
    destruct (Nat.eqb_spec (n mod 2) 0);lia.
  - intros s e. pose proof (proj1 (spectrum_law n s) e) as k.
    unfold LegalCount,both,eqN,leN,neN,parity,zero,successor in k.
    unfold leN,Best,choose,sameN,zero,parity,subN,three. pose proof (halves s).
    destruct (Nat.eqb_spec (n mod 2) 0);lia.
Qed.

Theorem odd_law : OddLaw.
Proof.
  intro k. unfold Best,choose,eqN,sameN,parity,zero,subN,addN,double,three.
  pose proof (halves (k+k+3)).
  destruct (Nat.eqb_spec ((k+k+3) mod 2) 0);lia.
Qed.

Lemma spin n b i (h : 3<=n) (hi : i<n) :
  Turn n b i<n /\ i<>Turn n b i /\ Turn n (notB b) (Turn n b i)=i /\
  Turn n b (Turn n b i)<>i.
Proof.
  destruct b; unfold Turn,choose,testLT,sameN,subN,one,zero,successor,notB;
    cbn [negb];
    repeat match goal with
      | |- context[?x <? ?y] => destruct (Nat.ltb_spec0 x y)
      | |- context[?x =? ?y] => destruct (Nat.eqb_spec x y)
    end; lia.
Qed.

Lemma around_iff n b i j : Drop (Around n b) i j <-> i<n /\ j=Turn n b i.
Proof.
  unfold Drop,Around,eqB,lit,andB,testLT,sameN.
  rewrite Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq. reflexivity.
Qed.

Theorem ring_law : RingLaw.
Proof.
  intros n b h. split.
  - intros i j d. apply around_iff in d. destruct d as [hi e]. subst j.
    destruct (spin _ b _ h hi) as [hj [ne _]].
    exact (conj hi (conj hj ne)).
  - intros i hi.
    pose proof (proj1 (spin _ b _ h hi)) as r.
    rewrite (slot_cost (Around n b) i (Turn n b i)
      (fun j d => proj2 (proj1 (around_iff _ _ _ _) d)) n).
    rewrite (proj2 (Nat.ltb_lt _ _) r).
    pose proof (proj2 (around_iff n b i _) (conj hi eq_refl)) as hit.
    unfold Drop,eqB,lit in hit. rewrite hit. reflexivity.
Qed.

Lemma opposite n b i j (hj : j<n) (a : Turn n b i=j) (r : Turn n (notB b) j=i) x y :
    Absent (Around n b) i x y -> Absent (Around n (notB b)) j x y.
Proof.
  assert (d : Drop (Around n (notB b)) j i) by
    exact (proj2 (around_iff _ _ _ _) (conj hj (eq_sym r))).
  intros [[e f]|[e f]];apply around_iff in f;unfold eqN in e.
  - subst x. right. split;[unfold eqN;lia|assumption].
  - subst y. left. split;[unfold eqN;lia|assumption].
Qed.

Theorem hidden_law : HiddenLaw.
Proof.
  intros n b i h hi. destruct (spin n b i h hi) as [hj [ne [e _]]].
  split;[assumption|]. split;[assumption|]. intros x y. split.
  - exact (opposite n b _ _ hj eq_refl e x y).
  - assert (q : notB (notB b)=b) by (destruct b;reflexivity).
    assert (a : Turn n (notB (notB b)) i=Turn n b i) by now rewrite q.
    pose proof (opposite n (notB b) _ _ hi e a x y) as r. now rewrite q in r.
Qed.

Theorem visible_law : VisibleLaw.
Proof.
  intros n b i j h hi _ e. destruct (Nat.eq_dec i j) as [v|ne];[assumption|].
  pose proof (proj2 (around_iff n b i (Turn n b i)) (conj hi eq_refl)) as d.
  destruct (collision_law _ _ _ _ ne e _ d) as [a r].
  unfold eqN in a. subst j. apply around_iff in r.
  exact (False_rect _ (proj2 (proj2 (proj2 (spin n b i h hi))) (eq_sym (proj2 r)))).
Qed.
