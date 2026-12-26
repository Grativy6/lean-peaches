From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime OmissionClock.

Definition Above : nat -> View -> nat -> nat :=
fun n h q => size n (fun i => ltBit q (h i))
.

Definition Choices : nat -> nat -> View -> View :=
fun b n h q => addN (minus b q) (Above n h q)
.

Definition At : nat -> nat -> View -> View :=
fun b n h x => choose (ltBit x n)
  (Width b h x) (Choices b n h (minus x n))
.

Definition Factorial : nat -> nat :=
fun m => productTo successor m
.

Definition Free : nat -> nat -> nat -> Menu -> Mark -> Mark :=
fun t k m d s i => andB (s i) (notB (Lock t k m d s i))
.

Definition Mobile : nat -> nat -> nat -> Menu -> View :=
fun t k m d q => size m (Free t k m d (Remaining q))
.

Definition Certified : nat -> nat -> nat -> nat -> Menu -> View -> Prop :=
fun t k b n d h => both (Covers t k (addN b n) d (Remaining b))
  (both (Release t k b n d h) (Sorted b n h))
.

Definition Interchange : nat -> View :=
fun p i => choose (sameN i p) (successor p)
  (choose (sameN i (successor p)) p i)
.

Definition Adjacent : nat -> nat -> nat -> Menu -> Menu -> View -> Prop :=
fun b n p d e f => both (ltN (successor p) b)
  (both (Order (addN b n) f)
    (both (allN (fun i => implies (ltN i b) (eqN (f i) (Interchange p i))))
      (allN (fun i => implies (ltN i (addN b n))
        (allN (fun x => eqB (e i x) (d (f i) x)))))))
.

Definition Rest : nat -> View -> nat -> nat :=
fun m u p => productTo (fun i => choose (sameN i p) one (u i)) m
.

Definition RenameExample : View :=
fun i => choose (sameN i zero) one (choose (sameN i one) zero
  (choose (sameN i two) four (choose (sameN i four) two i)))
.

Definition Outside : Menu :=
fun i _ => notB (sameN i two)
.

Definition Moved : Menu :=
fun i x => Outside (RenameExample i) x
.

Definition Example : nat -> Menu :=
fun a i x => bitIf (sameN i a) off
  (orB (ltBit i two) (notB (sameN i (addN x two))))
.

Definition BoundLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allN (fun q =>
  implies (leN q b) (both (leN (minus b q) (Choices b n h q))
    (leN (Choices b n h q) (addN (minus b q) n)))))))
.

Definition CrossLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allN (fun i => allN (fun q =>
  implies (Sorted b n h) (implies (ltN i n) (implies (ltN q b)
    (both (iffP (ltN (Width b h i) (Choices b n h q)) (ltN q (h i)))
      (iffP (ltN (Choices b n h q) (Width b h i)) (leN (h i) q))))))))))
.

Definition PartitionLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  implies (Sorted b n h)
    (Order (addN n b) (fun i => minus (At b n h i) one)))))
.

Definition CompleteLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allN (fun z =>
  implies (Sorted b n h) (implies (ltN zero z)
    (implies (leN z (addN n b)) (someN (fun i =>
       both (ltN i (addN n b)) (eqN (At b n h i) z)))))))))
.

Definition ProductLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  implies (Sorted b n h)
    (eqN (times (Count b n h) (productTo (Choices b n h) b)) (Factorial (addN b n))))))
.

Definition AvailableLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h => allN (fun q =>
  implies (Certified t k b n d h) (implies (leN q b)
    (eqN (Mobile t k (addN b n) d q) (Choices b n h q))))))))))
.

Definition BalanceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h =>
  implies (Certified t k b n d h)
    (eqN (times (Count b n h) (productTo (Mobile t k (addN b n) d) b)) (Factorial (addN b n)))))))))
.

Definition RenameLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMenu (fun e =>
  allMap (fun f => eachMark (fun s => eachMark (fun a =>
  implies (Order m f)
    (implies (allN (fun i => implies (ltN i m)
        (both (eqB (a i) (s (f i))) (allN (fun x => eqB (e i x) (d (f i) x))))))
      (eqN (size m (Free t k m e a)) (size m (Free t k m d s))))))))))))
.

Definition LocalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allN (fun q =>
  implies (Adjacent b n p d e f) (implies (leN q b) (implies (neN q (successor p))
    (eqN (Mobile t k (addN b n) d q) (Mobile t k (addN b n) e q)))))))))))))
.

Definition SwapLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (eqN (times (Count b n h) (Mobile t k (addN b n) d (successor p)))
        (times (Count b n g) (Mobile t k (addN b n) e (successor p))))))))))))))))
.

Definition EqualLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (iffP (eqN (Count b n h) (Count b n g))
        (eqN (Mobile t k (addN b n) d (successor p)) (Mobile t k (addN b n) e (successor p))))))))))))))))
.

Definition MoreLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (iffP (ltN (Count b n g) (Count b n h))
        (ltN (Mobile t k (addN b n) d (successor p)) (Mobile t k (addN b n) e (successor p))))))))))))))))
.

Definition RatioLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (leN (Count b n h) (times (successor n) (Count b n g)))))))))))))))
.

Definition ThirtyLaw : Prop :=
both (eqN (times (Count two three ThreeWaits) (Choices two three ThreeWaits one))
    (times (Count two three BothWait) (Choices two three BothWait one)))
  (eqN (times (Count two three ThreeWaits) (Choices two three ThreeWaits one))
    (times five six))
.

Definition OutsideLaw : Prop :=
both (Adjacent two three zero Outside Moved RenameExample)
  (both (eqN (Mobile one one five Outside three) two)
    (eqN (Mobile one one five Moved three) one))
.

Definition WitnessLaw : Prop :=
allN (fun n => allN (fun p =>
  implies (ltN zero n) (implies (ltN p two)
    (Certified n one two n (Example p) (fun _ => successor p)))))
.

Definition SharpLaw : Prop :=
allN (fun n =>
  implies (ltN zero n)
    (both (Adjacent two n zero (Example zero) (Example one) (Interchange zero))
      (eqN (Count two n (fun _ => one)) (times (successor n) (Count two n (fun _ => two))))))
.

Definition flip (n x y:nat) := if y=?x then n else if y=?n then x else y.

Lemma twice n x y : flip n x (flip n x y)=y.
Proof.
  unfold flip.
  destruct (Nat.eqb_spec y x) as [->|l].
  - destruct (Nat.eqb_spec n x);[assumption|rewrite Nat.eqb_refl;reflexivity].
  - destruct (Nat.eqb_spec y n) as [->|u].
    + rewrite Nat.eqb_refl. reflexivity.
    + rewrite (proj2 (Nat.eqb_neq y x) l),(proj2 (Nat.eqb_neq y n) u). reflexivity.
Qed.

Lemma cut_order n f (o:Order (S n) f) :
    Order n (fun i => flip n (f n) (f i)).
Proof.
  destruct o as [ran sep]. split.
  - intros i hi. unfold ltN in hi|-*.
    pose proof (ran i (Nat.lt_lt_succ_r _ _ hi)) as a.
    pose proof (ran n (Nat.lt_succ_diag_r n)) as b.
    assert (diff:f i<>f n).
    { intro e. pose proof (sep _ _ (Nat.lt_lt_succ_r _ _ hi) (Nat.lt_succ_diag_r n) e) as v.
      unfold eqN in v. lia. }
    unfold ltN in a,b. unfold flip. rewrite (proj2 (Nat.eqb_neq _ _) diff).
    destruct (Nat.eqb_spec (f i) n);lia.
  - intros i j hi hj eq. unfold eqN in eq. apply (f_equal (flip n (f n))) in eq.
    rewrite !twice in eq. exact (sep i j (Nat.lt_lt_succ_r _ _ hi) (Nat.lt_lt_succ_r _ _ hj) eq).
Qed.

Fixpoint fold (join:nat -> nat -> nat) (start:nat) (g:View) (n:nat) : nat :=
  match n with 0 => start | S u => join (fold join start g u) (g u) end.

Lemma fold_same n g h join start (e:forall i,i<n -> g i=h i) :
    fold join start g n=fold join start h n.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [fold].
  rewrite (e n (Nat.lt_succ_diag_r _)),ih;[reflexivity|].
  intros i l. apply e. lia.
Qed.

Lemma exchange n x join start (comm:forall a b c,join (join a b) c=join (join a c) b)
    (g:View) y (l:x<n) :
    join (fold join start (fun i => if i=?x then y else g i) n) (g x)=
    join (fold join start g n) y.
Proof.
  induction n as [|n ih];[lia|]. cbn [fold].
  destruct (Nat.eq_dec n x) as [e|ne].
  - subst x. rewrite Nat.eqb_refl.
    assert (u:forall i,i<n -> (if i=?n then y else g i)=g i).
    { intros i hi. rewrite (proj2 (Nat.eqb_neq i n) ltac:(lia)). reflexivity. }
    rewrite (fold_same n _ _ join start u). apply comm.
  - rewrite (proj2 (Nat.eqb_neq _ _) ne), (comm _ (g n) (g x)),ih;[apply comm|lia].
Qed.

Lemma rearrange n join start (comm:forall a b c,join (join a b) c=join (join a c) b)
    (f g:View) (o:Order n f) :
    fold join start (fun i => g (f i)) n=fold join start g n.
Proof.
  revert f g o. induction n as [|n ih];intros f g o;[reflexivity|].
  pose proof (proj1 o n (Nat.lt_succ_diag_r n)) as l. unfold ltN in l.
  set (u:=fun i => g (flip n (f n) i)).
  set (v:=fun i => flip n (f n) (f i)).
  assert (s:forall i,i<n -> g (f i)=u (v i)) by (intros;unfold u,v;now rewrite twice).
  cbn [fold]. rewrite (fold_same n _ _ join start s), (ih v u (cut_order n f o)).
  destruct (Nat.eq_dec (f n) n) as [eq|ne].
  - assert (same:forall i,i<n -> u i=g i).
    { intros i hi. unfold u,flip. rewrite eq,(proj2 (Nat.eqb_neq i n) ltac:(lia)). reflexivity. }
    rewrite (fold_same n _ _ join start same),eq. reflexivity.
  - assert (same:forall i,i<n -> u i=(if i=?f n then g n else g i)).
    { intros i hi. unfold u,flip. rewrite (proj2 (Nat.eqb_neq i n) ltac:(lia)).
      destruct (i=?f n);reflexivity. }
    rewrite (fold_same n u (fun i => if i=?f n then g n else g i) join start same).
    apply exchange;[exact comm|lia].
Qed.

Lemma fold_size (f:Mark) n : fold Nat.add 0 (fun i => if f i then 1 else 0) n=size n f.
Proof. induction n;cbn [size fold];congruence. Qed.

Lemma change_size n p (o:Order n p) g :
    size n (fun i => g (p i))=size n g.
Proof.
  rewrite <- !fold_size.
  exact (rearrange n Nat.add 0 ltac:(intros;lia) p (fun i => if g i then 1 else 0) o).
Qed.

Lemma size_zero n g (z:forall i,i<n -> g i=false) : size n g=0.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [size].
  rewrite (z n (Nat.lt_succ_diag_r _)),ih;[reflexivity|]. intros i l. apply z. lia.
Qed.

Lemma nonempty n g i (l:i<n) (u:g i=true) : 0<size n g.
Proof.
  induction n as [|n ih];[lia|]. cbn [size].
  destruct (Nat.eq_dec i n) as [->|ne];[rewrite u;lia|]. specialize (ih ltac:(lia)). lia.
Qed.

Lemma onto n p (o:Order n p) x (l:x<n) : exists i,i<n /\ p i=x.
Proof.
  destruct (anyIndex n (fun i => sameN (p i) x)) eqn:v.
  - rewrite any_ok in v. destruct v as [i [hi same]]. exists i. split;[exact hi|].
    apply Nat.eqb_eq. exact same.
  - rewrite not_exists in v.
    pose proof (size_zero n _ v) as z. pose proof (change_size n p o (fun i => sameN i x)) as c.
    pose proof (nonempty n (fun i => sameN i x) x l (Nat.eqb_refl x)).
    cbn beta in c. lia.
Qed.

Lemma fold_prod g n : fold Nat.mul 1 g n=productTo g n.
Proof. induction n;cbn [fold productTo];congruence. Qed.

Lemma change_prod n p (o:Order n p) g :
    productTo (fun i => g (p i)) n=productTo g n.
Proof.
  rewrite <- !fold_prod. apply rearrange;[intros;nia|exact o].
Qed.

Lemma prod_ext n f g (h:forall i,i<n -> f i=g i) :
    productTo f n=productTo g n.
Proof. rewrite <- !fold_prod. apply fold_same. exact h. Qed.

Lemma size_ext n f g (h:forall i,i<n -> f i=g i) : size n f=size n g.
Proof. rewrite <- !fold_size. apply fold_same. intros i hi. now rewrite h. Qed.

Lemma up n a b (sub:forall i,i<n -> a i=true -> b i=true) : size n a<=size n b.
Proof. apply monotone. exact sub. Qed.

Lemma lower_bound n i a (l:i<=n) (front:forall j,j<i -> a j=true) : i<=size n a.
Proof.
  revert i l front. induction n as [|n ih];intros i l front;[lia|].
  cbn [size]. destruct (Nat.le_gt_cases i n) as [u|u].
  - specialize (ih i u front). lia.
  - specialize (ih n (Nat.le_refl n) ltac:(intros;apply front;lia)).
    rewrite (front n u). lia.
Qed.

Lemma upper_bound n i a (back:forall j,i<=j -> j<n -> a j=false) : size n a<=i.
Proof.
  induction n as [|n ih];[apply Nat.le_0_l|].
  destruct (Nat.le_gt_cases i n) as [l|l].
  - cbn [size]. rewrite (back n l ltac:(lia)),Nat.add_0_r. apply ih.
    intros j lo hi. apply back;lia.
  - pose proof (count_bound a (S n)). lia.
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros b n h q l. unfold Choices,leN,minus,addN,both,Above.
  pose proof (count_bound (fun i => ltBit q (h i)) n). lia.
Qed.

Lemma below b n h (s:Sorted b n h) i (hi:i<n) q (u:q<h i) :
    S i<=Above n h q.
Proof.
  apply lower_bound;[exact hi|]. intros j hj. apply Nat.ltb_lt.
  destruct (Nat.eq_dec i j) as [->|ne];[exact u|].
  pose proof (proj2 s j i ltac:(unfold ltN;lia) hi) as l. unfold leN in l. lia.
Qed.

Lemma above b n h (s:Sorted b n h) i q (u:h i<=q) :
    Above n h q<=i.
Proof.
  apply upper_bound. intros j l hj. apply Nat.ltb_ge.
  destruct (Nat.eq_dec i j) as [->|ne];[exact u|].
  pose proof (proj2 s i j ltac:(unfold ltN;lia) hj) as y. unfold leN in y. lia.
Qed.

Theorem cross_law : CrossLaw.
Proof.
  intros b n h i q s hi hq.
  pose proof (proj1 s i hi) as l.
  unfold both,iffP,Width,Choices,successor,minus,addN,leN,ltN in *.
  destruct (Nat.lt_ge_cases q (h i)) as [u|u].
  - pose proof (below b n h s i hi q u). lia.
  - pose proof (above b n h s i q u). lia.
Qed.

Lemma increasing b n h (s:Sorted b n h) i j (l:i<j) (u:j<n) :
    Width b h i<Width b h j.
Proof.
  pose proof (proj1 s i ltac:(unfold ltN;lia)).
  pose proof (proj2 s i j l u). unfold leN,Width,successor,minus,addN in *. lia.
Qed.

Lemma decreasing b n h q r (l:q<r) (u:r<b) :
    Choices b n h r<Choices b n h q.
Proof.
  assert (a:Above n h r<=Above n h q).
  { apply up. intros i _ y. apply Nat.ltb_lt. apply Nat.ltb_lt in y. lia. }
  unfold Choices,addN,minus. lia.
Qed.

Lemma slots b n h i (l:i<n+b) : 0<At b n h i /\ At b n h i<=n+b.
Proof.
  unfold At,ltBit,choose,minus.
  destruct (Nat.ltb_spec0 i n) as [lo|hi].
  - unfold Width,successor,minus,addN. lia.
  - pose proof (bound_law b n h (i-n) ltac:(unfold leN;lia)).
    unfold both,leN,minus,addN in *. lia.
Qed.

Lemma separate b n h (s:Sorted b n h) i j (l:i<j) (u:j<n+b) :
    At b n h i <> At b n h j.
Proof.
  unfold At,ltBit,choose,minus.
  destruct (Nat.ltb_spec0 i n) as [p|p];destruct (Nat.ltb_spec0 j n) as [q|q].
  - pose proof (increasing b n h s i j l q). lia.
  - pose proof (cross_law b n h i (j-n) s p ltac:(unfold ltN;lia)).
    unfold both,iffP,ltN,leN in *. lia.
  - lia.
  - pose proof (decreasing b n h (i-n) (j-n) ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem partition_law : PartitionLaw.
Proof.
  intros b n h s. split.
  - intros i hi. unfold ltN,minus,one,addN in *. pose proof (slots b n h i hi). lia.
  - intros i j hi hj e. unfold ltN,minus,one,addN,eqN in *.
    pose proof (slots b n h i hi). pose proof (slots b n h j hj).
    destruct (Nat.lt_trichotomy i j) as [l|[l|l]].
    + pose proof (separate b n h s i j l hj). lia.
    + exact l.
    + pose proof (separate b n h s j i l hi). lia.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  intros b n h z s pos high. unfold ltN,zero,addN,leN in pos,high.
  destruct (onto (n+b) _ (partition_law b n h s) (z-1) ltac:(lia)) as [i [hi v]].
  exists i. split;[exact hi|]. pose proof (slots b n h i hi).
  unfold eqN,minus,one in *. lia.
Qed.

Lemma prod_sum f n b : productTo f (n+b)=productTo f n * productTo (fun i => f (n+i)) b.
Proof.
  induction b as [|b ih].
  - rewrite Nat.add_0_r. cbn [productTo]. lia.
  - rewrite Nat.add_succ_r. cbn [productTo]. rewrite ih,Nat.mul_assoc. reflexivity.
Qed.

Theorem product_law : ProductLaw.
Proof.
  intros b n h s. assert (eq:productTo (At b n h) (n+b)=productTo successor (n+b)).
  { refine (eq_trans _ (change_prod (n+b) _ (partition_law b n h s) successor)).
    apply prod_ext. intros i hi. pose proof (slots b n h i hi).
    unfold minus,one,successor. lia. }
  rewrite prod_sum in eq.
  assert (a:productTo (At b n h) n=Count b n h).
  { apply prod_ext. intros i hi. unfold At,choose,ltBit. rewrite (proj2 (Nat.ltb_lt _ _) hi).
    reflexivity. }
  assert (c:productTo (fun i => At b n h (n+i)) b=productTo (Choices b n h) b).
  { apply prod_ext. intros i hi. unfold At,choose,ltBit,minus.
    rewrite (proj2 (Nat.ltb_ge (n+i) n) ltac:(lia)).
    replace (n+i-n) with i by lia. reflexivity. }
  rewrite a,c,(Nat.add_comm n b) in eq. exact eq.
Qed.

Lemma pending_drop t k b n d h (cert:Certified t k b n d h) q j (l:j<b) :
    Free t k (b+n) d (Remaining q) j=Remaining q j.
Proof.
  unfold Free,andB. destruct (Remaining q j) eqn:y;[|reflexivity].
  apply present in y.
  destruct (Lock t k (b+n) d (Remaining q) j) eqn:locked;[|reflexivity].
  destruct (proj1 (lock_law t k (b+n) d (Remaining q) j) locked) as [a [v [yes s]]].
  assert (hit:HitList t (b+n) d a) by (exists j;split;[unfold ltN;lia|exact yes]).
  destruct (proj1 cert a v hit)
    as [i [hi [u p]]].
  apply present in u. specialize (s i hi ltac:(unfold neN;lia) p). apply absent in s. lia.
Qed.

Lemma pending_keep t k b n d h (cert:Certified t k b n d h) q i (l:i<n) (u:q<=b) :
    Free t k (b+n) d (Remaining q) (b+i)=ltBit q (h i).
Proof.
  destruct (proj1 (proj2 cert) i l) as [hb [ok first]].
  unfold Free,andB,notB,ltBit. rewrite (proj2 (present q (b+i)) ltac:(lia)).
  destruct (Nat.ltb_spec0 q (h i)) as [e|e].
  - destruct (Lock t k (b+n) d (Remaining q) (b+i)) eqn:locked;[|reflexivity].
    specialize (first q (proj1 (lock_law _ _ _ _ _ _) locked)). unfold leN in first. lia.
  - pose proof (proj2 (lock_law _ _ _ _ _ _) (ready_law t k b n d i (h i) q ltac:(unfold leN;lia) ok)) as active.
    unfold eqB,lit,addN in active. rewrite active. reflexivity.
Qed.

Lemma size_add s m n : size (m+n) s=size m s+size n (fun i => s (m+i)).
Proof.
  induction n as [|n ih].
  - rewrite Nat.add_0_r. cbn [size]. lia.
  - rewrite Nat.add_succ_r. cbn [size]. rewrite ih. lia.
Qed.

Lemma remaining_size b q : size b (Remaining q)=b-q.
Proof.
  induction b as [|b ih];[reflexivity|].
  cbn [size]. rewrite ih. destruct (Nat.le_gt_cases q b) as [u|u].
  - rewrite (proj2 (present _ _) u). lia.
  - rewrite (proj2 (absent _ _) u). lia.
Qed.

Theorem available_law : AvailableLaw.
Proof.
  intros t k b n d h q cert qb. unfold Mobile,eqN,Choices,addN,minus.
  rewrite size_add. f_equal.
  - transitivity (size b (Remaining q));[apply size_ext|apply remaining_size].
    intros i l. exact (pending_drop t k b n d h cert q i l).
  - apply size_ext. intros i l. exact (pending_keep t k b n d h cert q i l qb).
Qed.

Theorem balance_law : BalanceLaw.
Proof.
  intros t k b n d h cert.
  assert (eq:productTo (Mobile t k (b+n) d) b=productTo (Choices b n h) b).
  { apply prod_ext. intros i hi. exact (available_law _ _ _ _ _ _ _ cert (Nat.lt_le_incl _ _ hi)). }
  unfold addN. rewrite eq. exact (product_law _ _ _ (proj2 (proj2 cert))).
Qed.

Lemma pull_test t d e i j (h:forall x,e i x=d j x) a :
    Accept t e i a <-> Accept t d j a.
Proof.
  unfold Accept,Sub,allN,implies,Support. split;intros g x l u;specialize (g x l u);
    rewrite h in *;assumption.
Qed.

Theorem rename_law : RenameLaw.
Proof.
  intros t k m d e f s a ord same.
  assert (test:forall i,i<m -> forall v,Accept t e i v <-> Accept t d (f i) v).
  { intros i hi v. apply pull_test. exact (proj2 (same i hi)). }
  assert (lock:forall i,i<m -> (Lock t k m e a i=true <-> Lock t k m d s (f i)=true)).
  { intros i hi. split;intro yes.
    - destruct (proj1 (lock_law _ _ _ _ _ _) yes) as [v [l [u only]]].
      apply (proj2 (lock_law _ _ _ _ _ _)). exists v. split;[exact l|].
      split;[exact (proj1 (test i hi v) u)|]. intros j hj ne pass.
      destruct (onto m f ord j hj) as [p [hp ep]]. subst j.
      rewrite <- (proj1 (same p hp)). apply only;try assumption.
      + intro y. apply ne. now rewrite y.
      + exact (proj2 (test p hp v) pass).
    - destruct (proj1 (lock_law _ _ _ _ _ _) yes) as [v [l [u only]]].
      apply (proj2 (lock_law _ _ _ _ _ _)). exists v. split;[exact l|].
      split;[exact (proj2 (test i hi v) u)|]. intros j hj ne pass.
      rewrite (proj1 (same j hj)). apply only.
      + exact (proj1 ord _ hj).
      + intro y. apply ne. exact (proj2 ord _ _ hi hj y).
      + exact (proj1 (test j hj v) pass). }
  refine (eq_trans _ (change_size m f ord (Free t k m d s))).
  apply size_ext. intros i hi. unfold Free. rewrite (proj1 (same i hi)).
  specialize (lock i hi). destruct (Lock t k m e a i),(Lock t k m d s (f i));try reflexivity.
  - pose proof (proj1 lock eq_refl). discriminate.
  - pose proof (proj2 lock eq_refl). discriminate.
Qed.

Lemma inside b p i (hp:S p<b) (hi:i<b) : Interchange p i<b.
Proof.
  unfold Interchange,sameN,choose,successor. destruct (i=?p),(i=?S p);lia.
Qed.

Lemma invol p i : Interchange p (Interchange p i)=i.
Proof.
  unfold Interchange,sameN,choose,successor.
  destruct (Nat.eqb_spec i p) as [->|l].
  - rewrite (proj2 (Nat.eqb_neq (S p) p) ltac:(lia)),Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec i (S p)) as [->|u].
    + rewrite Nat.eqb_refl. reflexivity.
    + rewrite (proj2 (Nat.eqb_neq _ _) l),(proj2 (Nat.eqb_neq _ _) u). reflexivity.
Qed.

Lemma change_preserves b n p d e f (a:Adjacent b n p d e f) q
    (qb:q<=b) (away:q<>S p) i (hi:i<b+n) :
    Remaining q i=Remaining q (f i).
Proof.
  destruct a as [l [ord [flip' _]]]. unfold ltN,successor in l.
  destruct (Nat.lt_ge_cases i b) as [old|old].
  - rewrite (flip' i old). unfold Interchange,sameN,choose,successor.
    destruct (Nat.eqb_spec i p) as [->|x].
    + destruct (Nat.le_gt_cases q p).
      * rewrite (proj2 (present q p) ltac:(lia)),(proj2 (present q (S p)) ltac:(lia)). reflexivity.
      * rewrite (proj2 (absent q p) ltac:(lia)),(proj2 (absent q (S p)) ltac:(lia)). reflexivity.
    + destruct (Nat.eqb_spec i (S p)) as [->|y];[|reflexivity].
      destruct (Nat.le_gt_cases q p).
      * rewrite (proj2 (present q p) ltac:(lia)),(proj2 (present q (S p)) ltac:(lia)). reflexivity.
      * rewrite (proj2 (absent q p) ltac:(lia)),(proj2 (absent q (S p)) ltac:(lia)). reflexivity.
  - assert (target:b<=f i).
    { destruct (Nat.lt_ge_cases (f i) b) as [v|v];[|lia].
      pose proof (inside _ _ _ l v) as lt.
      assert (hit:f (Interchange p (f i))=f i) by (rewrite (flip' _ lt);apply invol).
      pose proof (proj2 ord (Interchange p (f i)) i ltac:(unfold ltN,addN;lia) hi hit) as clash.
      unfold eqN in clash. lia. }
    rewrite (proj2 (present q i) ltac:(lia)),(proj2 (present q (f i)) ltac:(lia)). reflexivity.
Qed.

Theorem local_law : LocalLaw.
Proof.
  intros t k b n p d e f q a qb ne. symmetry.
  apply (rename_law t k (b+n) d e f (Remaining q) (Remaining q) (proj1 (proj2 a))).
  intros i hi. split;[exact (change_preserves _ _ _ _ _ _ a q qb ne i hi)|].
  exact (proj2 (proj2 (proj2 a)) i hi).
Qed.

Lemma without_one n p u (l:p<n) : productTo u n=u p*Rest n u p.
Proof.
  induction n as [|n ih];[lia|]. unfold Rest. cbn [productTo].
  destruct (Nat.eq_dec p n) as [->|e].
  - assert (same:productTo (fun i => choose (sameN i n) one (u i)) n=productTo u n).
    { apply prod_ext. intros i hi. unfold choose,sameN.
      rewrite (proj2 (Nat.eqb_neq i n) ltac:(lia)). reflexivity. }
    rewrite same. unfold choose,sameN,one. rewrite Nat.eqb_refl. nia.
  - specialize (ih ltac:(lia)). unfold Rest in ih. rewrite ih.
    unfold sameN,choose. rewrite (proj2 (Nat.eqb_neq n p) ltac:(lia)). nia.
Qed.

Lemma positive_product n u (pos:forall i,i<n -> 0<u i) : 0<productTo u n.
Proof.
  induction n as [|n ih];[apply Nat.lt_0_succ|].
  cbn [productTo]. apply Nat.mul_pos_pos;[apply ih;intros;apply pos;lia|apply pos;lia].
Qed.

Lemma bounds t k b n d h (cert:Certified t k b n d h) q (l:q<b) :
    0<Mobile t k (b+n) d q /\ b-q<=Mobile t k (b+n) d q /\
    Mobile t k (b+n) d q <= b-q+n.
Proof.
  pose proof (available_law t k b n d h q cert (Nat.lt_le_incl _ _ l)) as value.
  pose proof (bound_law b n h q (Nat.lt_le_incl _ _ l)) as u.
  unfold eqN,leN,addN,minus,both in value,u. lia.
Qed.

Theorem swap_law : SwapLaw.
Proof.
  intros t k b n p d e f h g sw left right.
  pose proof (proj1 sw) as l. unfold ltN,successor in l.
  set (U:=Mobile t k (b+n) d). set (V:=Mobile t k (b+n) e).
  assert (pos:0<Rest b U (S p)).
  { apply positive_product. intros i hi. unfold choose,one.
    destruct (sameN i (S p));[lia|exact (proj1 (bounds _ _ _ _ _ _ left _ hi))]. }
  assert (same:Rest b U (S p)=Rest b V (S p)).
  { apply prod_ext. intros i hi. unfold sameN,choose.
    destruct (Nat.eqb_spec i (S p)) as [eq|diff];[reflexivity|].
    exact (local_law _ _ _ _ _ _ _ _ _ sw (Nat.lt_le_incl _ _ hi) diff). }
  assert (eq:Count b n h*productTo U b=Count b n g*productTo V b).
  { exact (eq_trans (balance_law _ _ _ _ _ _ left) (eq_sym (balance_law _ _ _ _ _ _ right))). }
  rewrite (without_one _ _ _ l),(without_one b (S p) V l),<- same,!Nat.mul_assoc in eq.
  unfold eqN,addN,times,successor. fold U V. nia.
Qed.

Theorem equal_law : EqualLaw.
Proof.
  intros t k b n p d e f h g a s u.
  pose proof (swap_law _ _ _ _ _ _ _ _ _ _ a s u) as eq.
  pose proof (positive_law b n g) as hi.
  pose proof (proj1 (bounds t k b n e g u (S p) (proj1 a))) as l.
  unfold eqN,iffP,ltN,zero,addN,times,successor in *. split;intro y;nia.
Qed.

Theorem more_law : MoreLaw.
Proof.
  intros t k b n p d e f h g a s u.
  pose proof (swap_law _ _ _ _ _ _ _ _ _ _ a s u) as eq.
  pose proof (positive_law b n g) as hi.
  pose proof (proj1 (bounds t k b n d h s (S p) (proj1 a))) as l.
  unfold eqN,iffP,ltN,zero,addN,times,successor in *. split;intro y;nia.
Qed.

Theorem ratio_law : RatioLaw.
Proof.
  intros t k b n p d e f h g a s u.
  pose proof (swap_law _ _ _ _ _ _ _ _ _ _ a s u) as eq.
  pose proof (bounds t k b n d h s (S p) (proj1 a)) as l.
  pose proof (bounds t k b n e g u (S p) (proj1 a)) as r.
  unfold eqN,ltN,leN,addN,times,successor in *.
  assert (lim:Mobile t k (b+n) e (S p)<=S n*Mobile t k (b+n) d (S p)) by nia.
  pose proof (Nat.mul_le_mono_l _ _ (Count b n g) lim). nia.
Qed.

Theorem thirty_law : ThirtyLaw.
Proof. split;reflexivity. Qed.

Theorem outside_law : OutsideLaw.
Proof.
  split;[|split;reflexivity].
  split;[exact (Nat.lt_succ_diag_r 1)|]. split.
  - split.
    + intros i hi. change (i<5) in hi.
      destruct i as [|[|[|[|[|i]]]]];try (apply Nat.ltb_lt;reflexivity);lia.
    + intros i j hi hj eq. change (i<5) in hi. change (j<5) in hj.
      assert (inv:forall x,x<5 -> RenameExample (RenameExample x)=x).
      { intros [|[|[|[|[|x]]]]] xh;try reflexivity;lia. }
      unfold eqN in eq. apply (f_equal RenameExample) in eq. rewrite !inv in eq by assumption. exact eq.
  - split;[|intros i hi x;reflexivity]. intros [|[|i]] hi;try reflexivity.
    unfold ltN,two in hi. lia.
Qed.

Lemma single_size i n (l:i<n) : size n (fun x => sameN x i)=1.
Proof.
  induction n as [|n ih];[lia|]. cbn [size].
  destruct (Nat.eq_dec i n) as [->|e].
  - assert (z:size n (fun x => sameN x n)=0).
    { apply size_zero. intros x h. apply Nat.eqb_neq. lia. }
    rewrite z. unfold sameN. rewrite Nat.eqb_refl. reflexivity.
  - rewrite ih by lia. unfold sameN. rewrite (proj2 (Nat.eqb_neq n i) ltac:(lia)). reflexivity.
Qed.

Lemma one_only n a (small:size n a<=1) i x (hi:i<n) (hx:x<n) (u:a i=true) (v:a x=true) :
    i=x.
Proof.
  induction n as [|n ih];[lia|]. cbn [size] in small.
  destruct (Nat.eq_dec x n) as [->|ex].
  - rewrite v in small. destruct (Nat.eq_dec i n) as [e|ne];[exact e|].
    pose proof (nonempty n a i ltac:(lia) u). lia.
  - destruct (Nat.eq_dec i n) as [->|ne].
    + rewrite u in small. pose proof (nonempty n a x ltac:(lia) v). lia.
    + apply ih;lia.
Qed.

Lemma broad p a n : Accept n (Example p) p a.
Proof.
  intros x hx u. unfold Support,Example,bitIf,sameN. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma match_here p i : Support (Example p) (2+i) i=true.
Proof.
  unfold Support,Example,notB,sameN,bitIf,ltBit,two,addN,off,orB.
  destruct (2+i=?p);[reflexivity|]. rewrite (proj2 (Nat.ltb_ge (2+i) 2) ltac:(lia)).
  rewrite (proj2 (Nat.eqb_eq (2+i) (i+2)) ltac:(lia)). reflexivity.
Qed.

Lemma sole_example n p i (l:i<n) : Ready n one two n (Example p) i (S p).
Proof.
  exists (fun x => sameN x i). split;[rewrite (single_size _ _ l);reflexivity|].
  split.
  - intros x hx ok. unfold eqB,sameN,lit in ok. apply Nat.eqb_eq in ok. subst x.
    exact (match_here p i).
  - intros j hj ne pass. destruct (Nat.eq_dec j p) as [->|e].
    + apply absent. lia.
    + specialize (pass i l (Nat.eqb_refl i)).
      unfold eqB,Support,Example,notB,bitIf,sameN,ltBit,orB,addN,two,lit in pass.
      unfold neN,two,addN in ne.
      rewrite (proj2 (Nat.eqb_neq _ _) e),(proj2 (Nat.eqb_neq j (i+2)) ltac:(lia)) in pass.
      destruct (j<?2);discriminate.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros n p hn hp. unfold ltN,zero,two in hn,hp. split.
  - intros v small yes. unfold leN,one in small.
    destruct (anyIndex n v) eqn:y.
    + apply any_ok in y. destruct y as [x [hx h]].
      exists (2+x). split;[unfold ltN,two,addN;lia|]. split;[apply present;unfold two;lia|].
      intros i hi u. rewrite (one_only _ _ small i x hi hx u h). exact (match_here p x).
    + rewrite not_exists in y. exists 2. split;[unfold ltN,two,addN;lia|].
      split;[apply present;unfold two;lia|]. intros i hi h. specialize (y i hi).
      unfold eqB,lit in h. congruence.
  - split.
    + intros i l. split;[unfold leN,successor,two;lia|]. split;[exact (sole_example _ _ _ l)|].
      intros q [a [_ [_ only]]]. apply (proj1 (absent q p)).
      apply only;[unfold ltN,two,addN;lia|unfold neN,two,addN;lia|apply broad].
    + split;[intros i hi;unfold leN,successor,two;lia|intros i j l u;apply Nat.le_refl].
Qed.

Lemma reverse_pair n :
    Adjacent two n zero (Example zero) (Example one) (Interchange zero).
Proof.
  split;[exact (Nat.lt_succ_diag_r 1)|]. split.
  - split.
    + intros i hi. unfold ltN,two,addN in *. unfold Interchange,choose,zero,successor.
      destruct (sameN i 0),(sameN i 1);lia.
    + intros i j hi hj eq. unfold eqN in eq. apply (f_equal (Interchange zero)) in eq.
      rewrite !invol in eq. exact eq.
  - split;[intros i hi;reflexivity|]. intros [|[|i]] hi x;reflexivity.
Qed.

Lemma all_later n : Above n (fun _ => two) one=n.
Proof. unfold Above. induction n as [|n ih];[reflexivity|].
  cbn [size]. rewrite ih. change (n+1=S n). lia.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros n hn.
  pose proof (witness_law n zero hn ltac:(unfold ltN,zero,two;lia)) as l.
  pose proof (witness_law n one hn (Nat.lt_succ_diag_r 1)) as r.
  split;[exact (reverse_pair n)|].
  pose proof (swap_law _ _ _ _ _ _ _ _ _ _ (reverse_pair n) l r) as eq.
  assert (c:leN (successor zero) two) by (unfold leN,successor,zero,two;lia).
  rewrite (available_law _ _ _ _ _ _ _ l c),(available_law _ _ _ _ _ _ _ r c) in eq.
  assert (early:Choices two n (fun _ => one) one=1).
  { assert (u:Above n (fun _ => one) one=0) by (apply size_zero;intros;reflexivity).
    unfold Choices. rewrite u. reflexivity. }
  assert (late:Choices two n (fun _ => two) one=1+n).
  { unfold Choices. rewrite all_later. reflexivity. }
  change (Count two n (fun _ => one)*Choices two n (fun _ => one) one =
    Count two n (fun _ => two)*Choices two n (fun _ => two) one) in eq.
  rewrite early,late in eq. unfold eqN,times,successor. nia.
Qed.
