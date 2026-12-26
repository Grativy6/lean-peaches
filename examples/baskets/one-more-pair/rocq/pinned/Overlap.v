From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Printer.

Inductive Plan :=
  | leaf (answer : bool)
  | askA (bit : Profile -> bool) (next : bool -> Plan)
  | askB (bit : Profile -> bool) (next : bool -> Plan).
Definition allPlan (p : Plan -> Prop) := forall t, p t.
Definition somePlan (p : Plan -> Prop) := exists t, p t.
Definition someProfile (p : Profile -> Prop) := exists x, p x.
Definition empty : Profile := fun _ => false.
Definition full : Profile := fun _ => true.
Definition invert (a : Profile) : Profile := fun i => negb (a i).
Definition replaceAt (a : Profile) (i : nat) (v : bool) : Profile :=
  fun j => if Nat.eq_dec j i then v else a j.
Fixpoint depth (p : Plan) : nat :=
  match p with
  | leaf _ => 0
  | askA _ k | askB _ k => 1+max (depth (k false)) (depth (k true))
  end.
Fixpoint outcome (p : Plan) (a b : Profile) : bool :=
  match p with
  | leaf y => y
  | askA f k => outcome (k (f a)) a b
  | askB f k => outcome (k (f b)) a b
  end.
Fixpoint path (p : Plan) (a b : Profile) : nat :=
  match p with
  | leaf _ => 0
  | askA f k => 2*path (k (f a)) a b+asN (f a)
  | askB f k => 2*path (k (f b)) a b+asN (f b)
  end.
Fixpoint clear (n : nat) (a b : Profile) : bool :=
  match n with
  | 0 => true
  | S k => clear k a b && negb (a k && b k)
  end.
Fixpoint tell (n : nat) (finish : Profile -> Plan) : Plan :=
  match n with
  | 0 => finish empty
  | S k => askA (fun a => a k)
      (fun v => tell k (fun z => finish (replaceAt z k v)))
  end.
Fixpoint copied (n : nat) (a : Profile) : Profile :=
  match n with
  | 0 => empty
  | S k => replaceAt (copied k a) k (a k)
  end.

Definition Correct : nat -> Plan -> Prop :=
fun n t => allProfile (fun a => allProfile (fun b => eqB (outcome t a b) (clear n a b)))
.

Definition Feasible : nat -> nat -> Prop :=
fun n bits => somePlan (fun t => both (leN (depth t) bits) (Correct n t))
.

Definition PossibleA : Plan -> nat -> nat -> Prop :=
fun t r i => someProfile (fun a => someProfile (fun b =>
  both (eqN (path t a b) r) (eqB (a i) lit)))
.

Definition CheckLaw : Prop :=
allN (fun n => allProfile (fun a => allProfile (fun b =>
  iffP (eqB (clear n a b) lit)
    (allN (fun i => implies (ltN i n) (implies (eqB (a i) lit) (eqB (b i) off)))))))
.

Definition SummaryLaw : Prop :=
allN (fun n => allProfile (fun a => eqB (clear n a (invert a)) lit))
.

Definition RectangleLaw : Prop :=
allPlan (fun t => allProfile (fun a => allProfile (fun b =>
  allProfile (fun c => allProfile (fun d =>
    implies (eqN (path t a b) (path t c d))
      (both (eqN (path t a d) (path t a b)) (eqB (outcome t a b) (outcome t c d))))))))
.

Definition CutLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (allProfile (fun a => allProfile (fun b => implies (eqB (outcome t a b) lit)
    (allN (fun i => implies (ltN i n)
      (both (implies (eqB (a i) lit) (PossibleA t (path t a b) i))
            (implies (PossibleA t (path t a b) i) (eqB (b i) off))))))))))
.

Definition LeakLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (allProfile (fun a => allN (fun i => implies (ltN i n)
    (iffP (PossibleA t (path t a (invert a)) i) (eqB (a i) lit)))))))
.

Definition DistinctLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (Separate (power n) (fun v => path t (digit v) (invert (digit v))))))
.

Definition DepthLaw : Prop :=
allN (fun k => allPlan (fun t => implies (Correct (successor k) t)
  (ltN (power (successor k)) (power (depth t)))))
.

Definition SendAll : nat -> Plan :=
fun n => tell n (fun a => askB (clear n a) (fun v => leaf v))
.

Definition SendLaw : Prop :=
allN (fun n => both (eqN (depth (SendAll n)) (successor n)) (Correct n (SendAll n)))
.

Definition CostLaw : Prop :=
allN (fun k => allN (fun bits =>
  iffP (Feasible (successor k) bits) (ltN (successor k) bits)))
.

Definition ZeroLaw : Prop :=
Feasible zero zero
.

Definition DeskLaw : Prop :=
both (Feasible seventeen (successor seventeen)) (deny (Feasible seventeen seventeen))
.

Theorem check_law : CheckLaw.
Proof.
  intros n a b. unfold iffP,eqB,allN,ltN,implies,lit,off.
  induction n as [|k ih].
  - split;[intros;lia|reflexivity].
  - cbn [clear]. rewrite andb_true_iff,ih. split.
    + intros [ok last] i hi e. destruct (Nat.eq_dec i k) as [eq|ne].
      * subst. rewrite e in last. destruct (b k); [discriminate|reflexivity].
      * apply ok;auto;lia.
    + intro h. split.
      * intros i hi e. apply h; auto;lia.
      * destruct (a k) eqn:v; [rewrite (h k (Nat.lt_succ_diag_r k) v)|];reflexivity.
Qed.

Theorem summary_law : SummaryLaw.
Proof.
  intros n a. apply (proj2 (check_law _ _ _)). intros i _ e.
  unfold invert,eqB,off. now rewrite e.
Qed.

Lemma split_bit a b x y (e : 2*a+asN x = 2*b+asN y) : x=y /\ a=b.
Proof. destruct x,y;cbn [asN] in e;split;first [reflexivity|lia]. Qed.

Theorem rectangle_law : RectangleLaw.
Proof.
  intro p. induction p as [z|f k ih|f k ih]; intros a b c d e.
  - split;reflexivity.
  - cbn [eqN path] in e. destruct (split_bit _ _ _ _ e) as [s m].
    rewrite <- s in m. destruct (ih (f a) a b c d m) as [u v].
    unfold both,eqB,eqN. cbn [path outcome]. rewrite <- s,u,v. split;reflexivity.
  - cbn [eqN path] in e. destruct (split_bit _ _ _ _ e) as [s m].
    rewrite <- s in m. destruct (ih (f b) a b c d m) as [u v].
    unfold both,eqB,eqN. cbn [path outcome]. rewrite <- s,u,v. split;reflexivity.
Qed.

Theorem cut_law : CutLaw.
Proof.
  intros n t valid a b ok i hi. split.
  - intro e. exists a,b. now split.
  - intros [c [d [e k]]].
    destruct (rectangle_law t c d a b e) as [p r].
    assert (good : clear n c b=lit).
    { exact (eq_trans (eq_sym (valid c b))
        (eq_trans (proj2 (rectangle_law _ _ _ _ _ p)) (eq_trans r ok))). }
    exact (proj1 (check_law n c b) good i hi k).
Qed.

Theorem leak_law : LeakLaw.
Proof.
  intros n t valid a i hi.
  pose proof (eq_trans (valid a (invert a)) (summary_law n a)) as yes.
  destruct (cut_law n t valid a (invert a) yes i hi) as [u v].
  split;[|assumption]. intro h. specialize (v h).
  unfold eqB,invert,lit,off in *. destruct (a i);[reflexivity|discriminate].
Qed.

Lemma pack_agree m f g (h : forall k, k<m -> f k=g k) : pack m f=pack m g.
Proof.
  revert f g h. induction m as [|k ih];intros f g h; [reflexivity|].
  cbn [pack]. rewrite (h 0 ltac:(lia)).
  now rewrite (ih (fun i => f (S i)) (fun i => g (S i)) ltac:(intros;apply h;lia)).
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intros n t valid i j hi hj e.
  assert (same : forall k, k<n -> digit i k=digit j k).
  { intros k hk. pose proof (leak_law n t valid (digit i) k hk) as a.
    pose proof (leak_law n t valid (digit j) k hk) as b.
    unfold eqN in e. rewrite e in a. unfold iffP,eqB,lit in a,b.
    destruct (digit i k),(digit j k);intuition discriminate. }
  exact (eq_trans (eq_sym (number_law n i hi))
      (eq_trans (pack_agree _ _ _ same) (number_law n j hj))).
Qed.

Lemma branch_bound k a b v (ih : forall x, path (k x) a b < 2^depth (k x)) :
    2*path (k v) a b+asN v < 2^(1+max (depth (k false)) (depth (k true))).
Proof.
  assert (hi : depth (k v) <= max (depth (k false)) (depth (k true))) by (destruct v;lia).
  pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) hi) as hi'.
  specialize (ih v). change (2*path (k v) a b+asN v < 2^S (max (depth (k false)) (depth (k true)))).
  rewrite Nat.pow_succ_r by lia.
  destruct v;cbn [asN];lia.
Qed.

Lemma bounded t a b : path t a b < 2^depth t.
Proof.
  induction t as [y|f k ih|f k ih].
  - exact (Nat.lt_0_succ 0).
  - exact (branch_bound k a b (f a) ih).
  - exact (branch_bound k a b (f b) ih).
Qed.

Theorem depth_law : DepthLaw.
Proof.
  intros k t valid. set (n:=S k).
  set (cleanPath:=fun j => path t (digit j) (invert (digit j))).
  set (failPath:=path t full full).
  assert (diff : forall i, cleanPath i <> failPath).
  { intros i e.
    pose proof (eq_trans (valid _ _) (summary_law n (digit i))) as yes.
    assert (all : clear n full full=lit).
    { exact (eq_trans (eq_sym (valid full full))
        (eq_trans (eq_sym (proj2 (rectangle_law t _ _ _ _ e))) yes)). }
    pose proof (proj1 (check_law n full full) all 0 (Nat.lt_0_succ k) eq_refl) as bad.
    discriminate. }
  set (encode:=fun i => if Nat.ltb i (power n) then cleanPath i else failPath).
  apply (proj1 (capacity_law (S (power n)) (power (depth t)))).
  exists encode. split.
  - intros i _. unfold encode. destruct (Nat.ltb i (power n)).
    + apply bounded.
    + apply bounded.
  - apply (proj2 (label_law _ _)).
    intros i j hi hj e. unfold encode,eqN in e.
    destruct (Nat.ltb i (power n)) eqn:l,(Nat.ltb j (power n)) eqn:r.
    + apply Nat.ltb_lt in l,r. exact (distinct_law n t valid i j l r e).
    + elim (diff _ e).
    + elim (diff _ (eq_sym e)).
    + apply Nat.ltb_ge in l,r. unfold ltN in hi,hj. unfold eqN. lia.
Qed.

Lemma tell_depth n m finish (h : forall a, depth (finish a)=m) :
  depth (tell n finish)=n+m.
Proof.
  revert finish h. induction n as [|k ih]; intros finish h.
  - exact (h empty).
  - cbn [tell depth]. rewrite !ih by (intro; apply h). lia.
Qed.

Lemma transmitted n finish a b :
    outcome (tell n finish) a b = outcome (finish (copied n a)) a b.
Proof.
  revert finish. induction n as [|k ih];intro finish; [reflexivity|].
  cbn [tell outcome]. rewrite ih. reflexivity.
Qed.

Lemma delivered n a i (h : i<n) : copied n a i=a i.
Proof.
  induction n as [|k ih];[lia|].
  cbn [copied]. unfold replaceAt. destruct (Nat.eq_dec i k); [now subst|].
  apply ih. lia.
Qed.

Theorem send_law : SendLaw.
Proof.
  intro n. split.
  - unfold eqN,successor. rewrite <- Nat.add_1_r. exact (tell_depth n 1 (fun a => askB (clear n a) (fun v => leaf v)) (fun _ => eq_refl)).
  - intros a b. unfold eqB,SendAll. rewrite transmitted. cbn [outcome].
    assert (e : forall m, m<=n -> clear m (copied n a) b = clear m a b).
    { induction m as [|k ih]; intro le;[reflexivity|].
      cbn [clear]. rewrite ih by lia. rewrite delivered by lia. reflexivity. }
    apply e. lia.
Qed.

Theorem cost_law : CostLaw.
Proof.
  intros k bits. split.
  - intros [t [d r]]. pose proof (depth_law k t r) as low.
    unfold ltN,power in low. unfold leN in d. unfold ltN.
    destruct (Nat.le_gt_cases bits (successor k)) as [le|gt]; [|exact gt].
    pose proof (Nat.pow_le_mono_r 2 _ _ ltac:(lia) (Nat.le_trans _ _ _ d le)). lia.
  - intro h. exists (SendAll (successor k)). split.
    + pose proof (proj1 (send_law (successor k))) as e.
      unfold leN. rewrite e. exact h.
    + exact (proj2 (send_law _)).
Qed.

Theorem zero_law : ZeroLaw.
Proof.
  exists (leaf true). split;[reflexivity|intros a b;reflexivity].
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - exact (proj2 (cost_law 16 18) (Nat.lt_succ_diag_r 17)).
  - intro h. exact (Nat.lt_irrefl 17 (proj1 (cost_law 16 17) h)).
Qed.
