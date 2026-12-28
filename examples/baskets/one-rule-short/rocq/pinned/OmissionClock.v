From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime.

Definition ltBit (a b:nat) := a <? b.
Definition quotient (a b:nat) := a / b.
Definition residue (a b:nat) := a mod b.
Fixpoint productTo (w:View) (n:nat) : nat :=
  match n with 0 => 1 | S u => productTo w u * w u end.

Fixpoint insertions (step:nat -> (nat -> View) -> nat -> View) (n:nat) : nat -> View :=
  match n with 0 => fun _ i => i | S u => step u (insertions step u) end.

Fixpoint firstTrue (n:nat) (p:Mark) : nat :=
  match n with 0 => 0 | S u => let x:=firstTrue u p in if p x then x else S u end.

Definition Remaining : nat -> Mark :=
fun q j => notB (ltBit j q)
.

Definition Ready : nat -> nat -> nat -> nat -> Menu -> nat -> nat -> Prop :=
fun t k b n d i q => someRead (fun a =>
  Alone t k (addN b n) d (Remaining q) (addN b i) a)
.

Definition Release : nat -> nat -> nat -> nat -> Menu -> View -> Prop :=
fun t k b n d h => allN (fun i => implies (ltN i n)
  (both (leN (h i) b) (both (Ready t k b n d i (h i))
    (allN (fun q => implies (Ready t k b n d i q) (leN (h i) q))))))
.

Definition Sequence : nat -> View -> Prop :=
fun b r => allN (fun i => allN (fun j =>
  implies (ltN i j) (implies (ltN j b) (ltN (r i) (r j)))))
.

Definition Sorted : nat -> nat -> View -> Prop :=
fun b n h => both (allN (fun i => implies (ltN i n) (leN (h i) b)))
  (allN (fun i => allN (fun j => implies (ltN i j)
    (implies (ltN j n) (leN (h j) (h i))))))
.

Definition After : nat -> nat -> View -> View -> Prop :=
fun b n h r => allN (fun i => implies (ltN i n)
  (allN (fun j => implies (ltN j (h i)) (ltN (r j) (r (addN b i))))))
.

Definition Allowed : nat -> nat -> View -> View -> Prop :=
fun b n h r => both (Order (addN b n) r) (both (Sequence b r) (After b n h r))
.

Definition History : nat -> nat -> nat -> nat -> Menu -> View -> Prop :=
fun t k b n d r => both (Order (addN b n) r) (both (Sequence b r)
  (Ends t k (addN b n) d r (Remaining b)))
.

Definition Width : nat -> View -> View :=
fun b h j => successor (minus (addN b j) (h j))
.

Definition Count : nat -> nat -> View -> nat :=
fun b n h => productTo (Width b h) n
.

Definition Raise : nat -> nat -> nat :=
fun p x => choose (ltBit x p) x (successor x)
.

Definition Lower : nat -> nat -> nat :=
fun p x => choose (ltBit x p) x (minus x one)
.

Definition Insert : nat -> nat -> View -> View :=
fun m p r i => choose (sameN i m) p (Raise p (r i))
.

Definition Extract : nat -> View -> View :=
fun m r i => Lower (r m) (r i)
.

Definition Unrank : nat -> nat -> View -> nat -> View :=
fun b n h => insertions
  (fun j old z => Insert (addN b j) (addN (h j) (residue z (Width b h j)))
    (old (quotient z (Width b h j)))) n
.

Definition Agree : nat -> View -> View -> Prop :=
fun m r u => allN (fun i => implies (ltN i m) (eqN (r i) (u i)))
.

Definition Enumerates : nat -> nat -> View -> Prop :=
fun b n h => both
  (allN (fun z => implies (ltN z (Count b n h)) (Allowed b n h (Unrank b n h z))))
  (allMap (fun r => implies (Allowed b n h r) (someN (fun z => both (ltN z (Count b n h))
    (both (Agree (addN b n) (Unrank b n h z) r)
      (allN (fun w => implies (ltN w (Count b n h))
        (implies (Agree (addN b n) (Unrank b n h w) r) (eqN z w)))))))))
.

Definition Rise : nat -> nat -> nat -> nat -> Menu -> View :=
fun t k b n d i => firstTrue b (fun q =>
  Lock t k (addN b n) d (Remaining q) (addN b i))
.

Definition ThreeWaits : View :=
fun i => minus two i
.

Definition BothWait : View :=
fun i => choose (ltBit i two) two zero
.

Definition ReadyLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allN (fun i => allN (fun p => allN (fun q =>
  implies (leN p q) (implies (Ready t k b n d i p) (Ready t k b n d i q))))))))))
.

Definition RiseLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  implies (FinalOnly t k (addN b n) d (Remaining b))
    (Release t k b n d (Rise t k b n d)))))))
.

Definition TimedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h => allMap (fun r => allN (fun i =>
  implies (Release t k b n d h) (implies (Sequence b r) (implies (ltN i n)
    (iffP (someRead (fun a => Timely t k (addN b n) d r (Remaining b) (addN b i) a))
      (allN (fun j => implies (ltN j (h i)) (ltN (r j) (r (addN b i))))))))))))))))
.

Definition HistoryLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h => allMap (fun r =>
  implies (Covers t k (addN b n) d (Remaining b))
    (implies (Release t k b n d h) (iffP (History t k b n d r) (Allowed b n h r))))))))))
.

Definition FrontLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allMap (fun r => allN (fun q =>
  implies (Allowed b n h r) (implies (leN q b)
    (implies (allN (fun i => implies (ltN i n) (leN q (h i))))
      (allN (fun j => implies (ltN j q) (eqN (r j) j))))))))))
.

Definition InsertLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allMap (fun r => allN (fun p =>
  implies (Sorted b (successor n) h) (implies (Allowed b n h r)
    (implies (leN (h n) p) (implies (leN p (addN b n))
      (Allowed b (successor n) h (Insert (addN b n) p r))))))))))
.

Definition ExtractLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allMap (fun r =>
  implies (Sorted b (successor n) h) (implies (Allowed b (successor n) h r)
    (both (leN (h n) (r (addN b n))) (both (leN (r (addN b n)) (addN b n))
      (Allowed b n h (Extract (addN b n) r)))))))))
.

Definition RestoreLaw : Prop :=
allN (fun m => allMap (fun r =>
  implies (Order (successor m) r)
    (Agree (successor m) (Insert m (r m) (Extract m r)) r)))
.

Definition FactorLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  eqN (Count b (successor n) h)
    (times (Count b n h) (Width b h n)))))
.

Definition PositiveLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  ltN zero (Count b n h))))
.

Definition CountLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  implies (Sorted b n h) (Enumerates b n h))))
.

Definition IndexLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h =>
  implies (Covers t k (addN b n) d (Remaining b))
    (implies (Release t k b n d h) (implies (Sorted b n h)
      (both (allN (fun z => implies (ltN z (Count b n h)) (History t k b n d (Unrank b n h z))))
        (allMap (fun r => implies (History t k b n d r) (someN (fun z => both (ltN z (Count b n h))
          (both (Agree (addN b n) (Unrank b n h z) r)
            (allN (fun w => implies (ltN w (Count b n h))
              (implies (Agree (addN b n) (Unrank b n h w) r) (eqN z w))))))))))))))))))
.

Definition FifteenLaw : Prop :=
eqN (Count two three ThreeWaits) (times three five)
.

Definition TenLaw : Prop :=
eqN (Count two three BothWait) (times two five)
.

Definition SortingLaw : Prop :=
both (eqN (Count one two Forward) four)
  (both (ltN zero (Count one two Forward))
    (deny (Allowed one two Forward (Unrank one two Forward zero))))
.

Lemma absent q j : Remaining q j=false <-> j<q.
Proof. unfold Remaining,notB,ltBit. rewrite Bool.negb_false_iff. apply Nat.ltb_lt. Qed.

Lemma present q j : Remaining q j=true <-> q<=j.
Proof. unfold Remaining,notB,ltBit. rewrite Bool.negb_true_iff. apply Nat.ltb_ge. Qed.

Lemma first_hit p n : firstTrue n p<=n /\
  (forall j,j<=n -> p j=true -> firstTrue n p<=j /\ p (firstTrue n p)=true).
Proof.
  induction n as [|n [bound ih]].
  - cbn [firstTrue]. split;[lia|]. intros j l hit. assert (j=0) by lia.
    subst j. split;[lia|assumption].
  - cbn [firstTrue]. destruct (p (firstTrue n p)) eqn:e.
    + split;[lia|]. intros j l hit. split;[|assumption].
      destruct (Nat.le_gt_cases j n);[exact (proj1 (ih j ltac:(lia) hit))|lia].
    + split;[lia|]. intros j l hit. destruct (Nat.le_gt_cases j n).
      * destruct (ih j ltac:(lia) hit) as [_ u]. discriminate.
      * assert (j=S n) by lia. subst j. split;[lia|assumption].
Qed.

Theorem ready_law : ReadyLaw.
Proof.
  intros t k b n d i p q le [a [l [u s]]].
  exists a. split;[exact l|]. split;[exact u|]. intros j hj ne ok.
  apply absent. exact (Nat.lt_le_trans _ _ _ (proj1 (absent p j) (s _ hj ne ok)) le).
Qed.

Theorem rise_law : RiseLaw.
Proof.
  intros t k b n d final i hi.
  set (p:=fun q => Lock t k (b+n) d (Remaining q) (b+i)).
  assert (valid:forall q,p q=true <-> Ready t k b n d i q) by (intro q;apply lock_law).
  assert (yes:p b=true).
  { apply valid. apply (proj2 final);[unfold ltN,addN in *;lia|apply present;unfold addN;lia]. }
  destruct (first_hit p b) as [l low].
  split;[exact l|]. split;[exact (proj1 (valid _) (proj2 (low b (Nat.le_refl b) yes)))|].
  intros q ready. destruct (Nat.le_gt_cases q b) as [old|later].
  - exact (proj1 (low q old (proj2 (valid q) ready))).
  - exact (Nat.le_trans _ _ _ l (Nat.lt_le_incl _ _ later)).
Qed.

Theorem timed_law : TimedLaw.
Proof.
  intros t k b n d h r i given seq hi.
  destruct (given i hi) as [hb [[a [l [y alone]]] low]]. split.
  - intros [v [[u [p only]] early]] j lt. unfold ltN,addN in lt|-*.
    destruct (Nat.lt_ge_cases (r j) (r (b+i))) as [ok|late];[assumption|].
    assert (small:Ready t k b n d i j).
    { exists v. split;[assumption|]. split;[assumption|].
      intros x hx ne pass. apply absent.
      pose proof (proj1 (absent b x) (only x hx ne pass)) as xb.
      specialize (early x hx ne pass). unfold ltN,addN in early.
      destruct (Nat.lt_trichotomy x j) as [l'|[e|l']];[assumption|subst x;lia|].
      pose proof (seq j x l' xb) as before. unfold ltN in before. lia. }
    specialize (low j small). unfold leN in low. lia.
  - intro enough. exists a. split.
    + split;[assumption|]. split;[assumption|]. intros j hj ne pass.
      apply absent. exact (Nat.lt_le_trans _ _ _ (proj1 (absent _ _) (alone _ hj ne pass)) hb).
    + intros j hj ne pass. exact (enough j (proj1 (absent _ _) (alone _ hj ne pass))).
Qed.

Theorem history_law : HistoryLaw.
Proof.
  intros t k b n d h r cover releases. split.
  - intros [ord [seq result]]. split;[exact ord|]. split;[exact seq|].
    pose proof (proj1 (receipt_law _ _ _ _ _ _ ord) result) as cert.
    intros i hi. apply (proj1 (timed_law t k b n d h r i releases seq hi)).
    apply (proj2 cert);[unfold ltN,addN in *;lia|apply present;unfold addN;lia].
  - intros [ord [seq after]]. split;[assumption|]. split;[assumption|].
    apply (proj2 (receipt_law _ _ _ _ _ _ ord)). split;[exact cover|].
    intros j hj held. apply present in held.
    unfold ltN,addN in hj. assert (hi:j-b<n) by lia.
    pose proof (proj2 (timed_law t k b n d h r (j-b) releases seq hi) (after (j-b) hi)) as ready.
    replace (addN b (j-b)) with j in ready by (unfold addN;lia). exact ready.
Qed.

Lemma ordered_floor b r (seq:Sequence b r) i (hi:i<b) : i<=r i.
Proof.
  induction i as [|i IH];[lia|].
  pose proof (seq i (S i) (Nat.lt_succ_diag_r i) hi) as y.
  unfold ltN in y. specialize (IH ltac:(lia)). lia.
Qed.

Lemma no_space m j r (ord:Order m r) (hj:j<m)
    (back:forall x,j<x -> x<m -> r j<r x) : r j<=j.
Proof.
  set (f:=fun i => r (S j+i)-S (r j)). destruct ord as [ran sep].
  pose proof (ran j hj) as hb. unfold ltN in hb.
  assert (price:m-S j <= m-S (r j)).
  { apply (proj1 (capacity_law _ _)). exists f. split.
    - intros i hi. unfold ltN in *. unfold f.
      pose proof (ran (S j+i) ltac:(unfold ltN;lia)) as lim. unfold ltN in lim.
      pose proof (back (S j+i) ltac:(lia) ltac:(lia)). lia.
    - apply (proj2 (label_law _ _)). intros i u hi hu e. unfold ltN in hi,hu.
      pose proof (back (S j+i) ltac:(lia) ltac:(lia)).
      pose proof (back (S j+u) ltac:(lia) ltac:(lia)).
      unfold eqN,f in e. assert (eq:r (S j+i)=r (S j+u)) by lia.
      pose proof (sep (S j+i) (S j+u) ltac:(unfold ltN;lia) ltac:(unfold ltN;lia) eq) as same.
      unfold eqN in *. lia. }
  lia.
Qed.

Theorem front_law : FrontLaw.
Proof.
  intros b n h r q [ord [seq after]] qb through j jq.
  unfold ltN,leN in jq,qb. assert (jb:j<b) by lia.
  apply Nat.le_antisymm;[|exact (ordered_floor b r seq j jb)].
  apply (no_space (b+n) j r ord ltac:(lia)).
  intros x l u. destruct (Nat.lt_ge_cases x b) as [e|e];[exact (seq _ _ l e)|].
  assert (i:x-b<n) by lia.
  pose proof (through (x-b) i) as hx. unfold leN in hx.
  pose proof (after (x-b) i j ltac:(unfold ltN;lia)) as a.
  replace (addN b (x-b)) with x in a by (unfold addN;lia). exact a.
Qed.

Lemma rising p x y (l:x<y) : Raise p x<Raise p y.
Proof. unfold Raise,choose,ltBit,successor. destruct (Nat.ltb_spec0 x p),(Nat.ltb_spec0 y p);lia. Qed.

Lemma lowering p x y (l:x<y) (ne:y<>p) (ne':x<>p) : Lower p x<Lower p y.
Proof. unfold Lower,choose,ltBit,minus,one. destruct (Nat.ltb_spec0 x p),(Nat.ltb_spec0 y p);lia. Qed.

Lemma shift i m p r (hi:i<m) : Insert m p r i=Raise p (r i).
Proof. unfold Insert,sameN. rewrite (proj2 (Nat.eqb_neq i m) ltac:(lia)). reflexivity. Qed.

Lemma last_slot m p r : Insert m p r m=p.
Proof. unfold Insert,sameN. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma insert_order m p r (ord:Order m r) (hp:p<=m) : Order (S m) (Insert m p r).
Proof.
  assert (bind:forall x,Raise p x<>p).
  { intro x. unfold Raise,choose,ltBit,successor. destruct (Nat.ltb_spec0 x p);lia. }
  destruct ord as [ran sep]. split.
  - intros i hi. unfold ltN in hi|-*. destruct (Nat.eq_dec i m) as [->|ne].
    + rewrite last_slot. lia.
    + rewrite shift by lia. pose proof (ran i ltac:(unfold ltN;lia)) as a.
      unfold ltN in a. unfold Raise,choose,ltBit,successor. destruct (Nat.ltb_spec0 (r i) p);lia.
  - intros i j hi hj e. unfold ltN in hi,hj. unfold eqN in e|-*.
    destruct (Nat.eq_dec i m) as [->|x];destruct (Nat.eq_dec j m) as [->|y].
    + reflexivity.
    + rewrite last_slot,shift in e by lia. exfalso. exact (bind _ (eq_sym e)).
    + rewrite last_slot,shift in e by lia. exfalso. exact (bind _ e).
    + rewrite (shift i m p r),(shift j m p r) in e by lia.
      apply (sep i j);try (unfold ltN;lia).
      destruct (Nat.lt_trichotomy (r i) (r j)) as [l|[v|l]];[|exact v|];
        pose proof (rising p _ _ l);lia.
Qed.

Lemma old_lower m r (ord:Order (S m) r) i (hi:i<m) : r i<>r m.
Proof.
  intro e. pose proof (proj2 ord i m ltac:(unfold ltN;lia) (Nat.lt_succ_diag_r m) e) as eq.
  unfold eqN in eq. lia.
Qed.

Lemma extract_order m r (ord:Order (S m) r) : Order m (Extract m r).
Proof.
  pose proof (proj1 ord m (Nat.lt_succ_diag_r m)) as p. unfold ltN in p.
  split.
  - intros i hi. unfold ltN in hi|-*. pose proof (old_lower m r ord i hi).
    pose proof (proj1 ord i ltac:(unfold ltN;lia)) as u. unfold ltN in u.
    unfold Extract,Lower,choose,ltBit,minus,one. destruct (Nat.ltb_spec0 (r i) (r m));lia.
  - intros i j hi hj e. unfold ltN in hi,hj. unfold Extract,eqN in e.
    pose proof (old_lower m r ord i hi) as a. pose proof (old_lower m r ord j hj) as b.
    apply (proj2 ord);try (unfold ltN;lia).
    destruct (Nat.lt_trichotomy (r i) (r j)) as [l|[v|l]].
    + pose proof (lowering _ _ _ l b a). lia.
    + exact v.
    + pose proof (lowering _ _ _ l a b). lia.
Qed.

Theorem insert_law : InsertLaw.
Proof.
  intros b n h r p sorted ok hp endp.
  pose proof (proj1 sorted n (Nat.lt_succ_diag_r n)) as hb.
  assert (front:forall j,j<h n -> r j=j).
  { apply (front_law b n h r (h n) ok hb). intros i hi.
    exact (proj2 sorted i n hi (Nat.lt_succ_diag_r n)). }
  destruct ok as [ord [seq after]]. unfold Allowed,addN,successor.
  rewrite Nat.add_succ_r. unfold leN,addN in hb,hp,endp.
  split;[apply insert_order;assumption|]. split.
  - intros i j l u. unfold ltN in *.
    rewrite (shift i (b+n) p r),(shift j (b+n) p r) by lia.
    exact (rising p _ _ (seq i j l u)).
  - intros i hi j hj.
    pose proof (proj1 sorted i hi) as up.
    unfold ltN,leN,addN,successor in hi,hj,up|-*.
    rewrite (shift j (b+n) p r) by lia.
    destruct (Nat.eq_dec i n) as [->|ne].
    + rewrite last_slot,front by assumption.
      unfold Raise,ltBit,choose. destruct (Nat.ltb_spec0 j p);lia.
    + rewrite (shift (b+i) (b+n) p r) by lia.
      exact (rising p _ _ (after i ltac:(unfold ltN;lia) j hj)).
Qed.

Theorem extract_law : ExtractLaw.
Proof.
  intros b n h r sorted [ord [seq after]].
  unfold addN,successor in ord. rewrite Nat.add_succ_r in ord.
  pose proof (proj1 ord _ (Nat.lt_succ_diag_r (b+n))) as last.
  split.
  - pose proof (proj1 sorted _ (Nat.lt_succ_diag_r n)) as bound.
    unfold leN,addN in *. destruct (Nat.lt_ge_cases (r (b+n)) (h n)) as [l|l];[|assumption].
    pose proof (after n (Nat.lt_succ_diag_r n) _ l) as a.
    pose proof (ordered_floor b r seq (r (b+n)) ltac:(lia)).
    unfold ltN,addN in a. lia.
  - split;[unfold leN,addN,ltN in *;lia|]. split;[exact (extract_order _ _ ord)|]. split.
    + intros i j l u. unfold ltN in l,u. unfold addN.
      exact (lowering _ _ _ (seq i j l u)
        (old_lower _ _ ord j ltac:(lia)) (old_lower _ _ ord i ltac:(lia))).
    + intros i hi j hj. unfold ltN in hi,hj.
      pose proof (proj1 sorted i (Nat.lt_lt_succ_r _ _ hi)) as up. unfold leN in up.
      exact (lowering _ _ _ (after i (Nat.lt_lt_succ_r _ _ hi) j hj)
        (old_lower _ _ ord (b+i) ltac:(lia)) (old_lower _ _ ord j ltac:(lia))).
Qed.

Theorem restore_law : RestoreLaw.
Proof.
  intros m r ord i hi. unfold ltN,successor in hi. unfold eqN.
  destruct (Nat.eq_dec i m) as [->|ne];[apply last_slot|].
  rewrite shift by lia. pose proof (old_lower m r ord i ltac:(lia)).
  unfold Extract,Raise,Lower,choose,ltBit,minus,one,successor.
  destruct (Nat.ltb_spec0 (r i) (r m));[rewrite (proj2 (Nat.ltb_lt _ _) l);reflexivity|].
  destruct (Nat.ltb_spec0 (r i-1) (r m));lia.
Qed.

Theorem factor_law : FactorLaw.
Proof. intros b n h. reflexivity. Qed.

Theorem positive_law : PositiveLaw.
Proof.
  intros b n h. unfold ltN,zero.
  induction n as [|n IH];[exact (Nat.lt_0_succ 0)|].
  change (0< Count b n h * Width b h n). apply Nat.mul_pos_pos;[assumption|apply Nat.lt_0_succ].
Qed.

Lemma shorter b n h (a:Sorted b (S n) h) : Sorted b n h.
Proof.
  destruct a as [x y]. split.
  - intros i l. apply x. exact (Nat.lt_lt_succ_r _ _ l).
  - intros i j l u. exact (y i j l (Nat.lt_lt_succ_r _ _ u)).
Qed.

Lemma unroll b n h z :
    Unrank b (S n) h z=Insert (b+n) (h n+z mod Width b h n) (Unrank b n h (z / Width b h n)).
Proof. reflexivity. Qed.

Lemma get_schedule b n h (s:Sorted b n h) z (l:z<Count b n h) : Allowed b n h (Unrank b n h z).
Proof.
  revert z s l. induction n as [|n IH];intros z s l.
  - split.
    + split;[intros i hi;exact hi|intros i j hi hj e;exact e].
    + split;[intros i j u hj;exact u|intros i hi;unfold ltN in hi;lia].
  - assert (pos:0<Width b h n) by apply Nat.lt_0_succ.
    pose proof (proj1 s n (Nat.lt_succ_diag_r n)) as hb. unfold leN in hb.
    pose proof (Nat.mod_upper_bound z (Width b h n) ltac:(lia)) as r.
    change (z<Count b n h * Width b h n) in l.
    rewrite unroll. apply insert_law;[exact s| |unfold leN;lia|].
    + apply IH;[exact (shorter _ _ _ s)|]. apply Nat.Div0.div_lt_upper_bound. nia.
    + unfold leN,addN. change (z mod Width b h n < S (b+n-h n)) in r. lia.
Qed.

Lemma lift_agree m p r u (e:Agree m r u) : Agree (S m) (Insert m p r) (Insert m p u).
Proof.
  intros i hi. unfold ltN in hi. unfold eqN. destruct (Nat.eq_dec i m) as [->|ne].
  - rewrite !last_slot. reflexivity.
  - rewrite (shift _ _ _ r),(shift _ _ _ u) by lia.
    rewrite (e i ltac:(unfold ltN;lia)). reflexivity.
Qed.

Lemma onto b n h r (s:Sorted b n h) (ok:Allowed b n h r) :
    exists z,z<Count b n h /\ Agree (b+n) (Unrank b n h z) r.
Proof.
  revert r s ok. induction n as [|n IH];intros r s ok.
  - exists 0. split;[exact (positive_law _ _ _)|].
    pose proof (front_law b 0 h r b ok (Nat.le_refl _) ltac:(intros i l;unfold ltN in l;lia)) as a.
    rewrite Nat.add_0_r. intros i hi. exact (eq_sym (a i hi)).
  - destruct (extract_law b n h r s ok) as [u [v short]].
    destruct (IH _ (shorter _ _ _ s) short) as [x [hx e]].
    unfold leN,addN in u,v. set (w:=Width b h n). set (a:=r (b+n)-h n).
    assert (pos:0<w) by apply Nat.lt_0_succ.
    assert (small:a<w) by (unfold a,w,Width,successor,minus,addN;lia).
    exists (w*x+a). split.
    + change (w*x+a<Count b n h*w). nia.
    + rewrite unroll,Nat.add_succ_r.
      assert (md:(w*x+a) mod w=a) by (symmetry;exact (Nat.mod_unique _ _ x _ small eq_refl)).
      assert (dv:(w*x+a)/w=x) by (symmetry;exact (Nat.div_unique _ _ _ a small eq_refl)).
      fold w. rewrite md,dv. replace (h n+a) with (r (b+n)) by (unfold a;lia).
      pose proof (proj1 ok) as ord. unfold addN in ord. rewrite Nat.add_succ_r in ord.
      intros i hi. exact (eq_trans (lift_agree _ (r (b+n)) _ _ e i hi)
        (restore_law (b+n) r ord i hi)).
Qed.

Lemma unique b n h (s:Sorted b n h) z w (l:z<Count b n h) (u:w<Count b n h)
    (e:Agree (b+n) (Unrank b n h z) (Unrank b n h w)) : z=w.
Proof.
  revert z w s l u e. induction n as [|n IH];intros z w s l u e.
  - change (z<1) in l. change (w<1) in u. lia.
  - assert (pos:0<Width b h n) by apply Nat.lt_0_succ.
    change (z<Count b n h*Width b h n) in l.
    change (w<Count b n h*Width b h n) in u.
    rewrite (unroll _ _ _ z),(unroll _ _ _ w),Nat.add_succ_r in e.
    pose proof (e (b+n) (Nat.lt_succ_diag_r _)) as top.
    unfold eqN in top. rewrite !last_slot in top.
    assert (same:z mod Width b h n=w mod Width b h n) by lia.
    rewrite same in e.
    assert (small:z/Width b h n=w/Width b h n).
    { apply IH;[exact (shorter _ _ _ s)|apply Nat.Div0.div_lt_upper_bound;nia|
                   apply Nat.Div0.div_lt_upper_bound;nia|].
      intros i hi. specialize (e i (Nat.lt_lt_succ_r _ _ hi)). unfold eqN in *.
      rewrite !shift in e by assumption.
      remember (Unrank b n h (z / Width b h n) i) as x.
      remember (Unrank b n h (w / Width b h n) i) as y.
      destruct (Nat.lt_trichotomy x y) as [a|[a|a]];[|assumption|];
        pose proof (rising (h n + w mod Width b h n) _ _ a);lia. }
    pose proof (Nat.div_mod z (Width b h n) ltac:(lia)) as zd.
    pose proof (Nat.div_mod w (Width b h n) ltac:(lia)) as wd.
    rewrite small,same in zd. lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intros b n h s. split.
  - intros z l. exact (get_schedule _ _ _ s z l).
  - intros r ok. destruct (onto _ _ _ _ s ok) as [z [l e]].
    exists z. split;[exact l|]. split;[exact e|].
    intros w u v. apply (unique _ _ _ s z w l u). intros i hi.
    exact (eq_trans (e i hi) (eq_sym (v i hi))).
Qed.

Theorem index_law : IndexLaw.
Proof.
  intros t k b n d h cover chosen sorted.
  destruct (count_law b n h sorted) as [yes all]. split.
  - intros z hz. exact (proj2 (history_law _ _ _ _ _ _ _ cover chosen) (yes z hz)).
  - intros r ok. exact (all r (proj1 (history_law _ _ _ _ _ _ _ cover chosen) ok)).
Qed.

Theorem fifteen_law : FifteenLaw.
Proof. reflexivity. Qed.

Theorem ten_law : TenLaw.
Proof. reflexivity. Qed.

Theorem sorting_law : SortingLaw.
Proof.
  split;[reflexivity|]. split;[apply positive_law|].
  intros [_ [_ after]].
  pose proof (after 1 (Nat.lt_succ_diag_r 1) 0 (Nat.lt_0_succ 0)) as bad.
  change (2<1) in bad. lia.
Qed.
