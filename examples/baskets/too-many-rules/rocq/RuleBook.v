From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups.

Fixpoint scan (a:nat) (f:nat -> nat -> nat) (n:nat) : nat :=
  match n with
  | O => a
  | S j => f j (scan a f j)
  end.

Definition Family := Mark -> Prop.
Definition Labeling := nat -> Mark -> Prop.
Definition eachFamily (p:Family -> Prop) := forall f,p f.
Definition eachLabeling (p:Labeling -> Prop) := forall h,p h.

Definition Choices : nat -> nat -> Menu -> View -> Prop :=
fun n m d w => allN (fun b => implies (ltN b n)
  (both (ltN (w b) m) (eqB (d b (w b)) lit)))
.

Definition Volume : nat -> nat -> Menu -> nat :=
fun n m d => scan one (fun b z => times z (size m (d b))) n
.

Definition Serial : nat -> nat -> Menu -> View -> nat :=
fun n m d w => scan zero (fun b z =>
  addN (times z (size m (d b))) (size (w b) (d b))) n
.

Definition Copies : nat -> nat -> View -> Menu :=
fun t k p i x => andB (notB (sameN i zero))
  (Specialists t k (p (minus i one)) x)
.

Definition Blocks : View -> Mark -> Menu :=
fun p a b j => andB (sameN (p j) b) (a j)
.

Definition Hits : nat -> nat -> View -> Mark -> Prop :=
fun n m p s => allN (fun b => implies (ltN b n)
  (someN (fun j => both (ltN j m)
    (both (eqN (p j) b) (eqB (s (successor j)) lit)))))
.

Definition Single : nat -> View -> Mark -> Prop :=
fun m p s => allN (fun j => allN (fun h =>
  implies (ltN j m) (implies (ltN h m) (implies (eqN (p j) (p h))
    (implies (eqB (s (successor j)) lit)
      (implies (eqB (s (successor h)) lit) (eqN j h)))))))
.

Definition Line : nat -> nat -> nat -> View -> Family :=
fun t k m p s => PrimeGroup t k (successor m) (Copies t k p) FirstOnly zero s
.

Definition Allowed : nat -> nat -> nat -> View -> Mark -> Family :=
fun t k m p a s => both (Line t k m p s)
  (allN (fun j => implies (ltN j m)
   (implies (eqB (s (successor j)) lit) (eqB (a j) lit))))
.

Definition Shows : nat -> View -> View -> Mark -> Prop :=
fun m p w s => both (eqB (s zero) off)
  (allN (fun j => implies (ltN j m)
    (iffP (eqB (s (successor j)) lit) (eqN (w (p j)) j))))
.

Definition Page : nat -> nat -> View -> Mark -> Labeling :=
fun n m p a z s => someMap (fun w =>
  both (Choices n m (Blocks p a) w)
    (both (eqN (Serial n m (Blocks p a) w) z) (Shows m p w s)))
.

Definition EqualOn : nat -> Mark -> Mark -> Prop :=
fun m s u => allN (fun j => implies (ltN j m) (eqB (s j) (u j)))
.

Definition Lists : nat -> nat -> Family -> Prop :=
fun m q f => someMenu (fun v => eachMark (fun s =>
  implies (f s) (someN (fun j => both (ltN j q) (EqualOn m s (v j))))))
.

Definition Indexed : nat -> nat -> Family -> Labeling -> Prop :=
fun m q f page =>
  both (allN (fun z => eachMark (fun s => implies (page z s) (both (ltN z q) (f s)))))
   (both (allN (fun z => implies (ltN z q) (someRead (fun s => page z s))))
    (both (eachMark (fun s => implies (f s) (someN (fun z => page z s))))
     (allN (fun z => allN (fun y => eachMark (fun s => eachMark (fun u =>
       implies (page z s) (implies (page y u) (iffP (eqN z y) (EqualOn m s u))))))))))
.

Definition Total : nat -> nat -> View -> Mark -> nat :=
fun n m p a => Volume n m (Blocks p a)
.

Definition AllRows : Mark :=
fun _ => lit
.

Definition Late : View -> Mark :=
fun r j => notB (lower (r (successor j)) (r zero))
.

Definition Missed : nat -> nat -> nat -> View -> View -> Family :=
fun t k m p r s => both (Line t k m p s)
  (deny (EarlierOne (successor m) r zero s))
.

Definition Cleared : nat -> nat -> View -> View -> Prop :=
fun n m p r => someN (fun b => both (ltN b n)
  (allN (fun j => implies (ltN j m)
   (implies (eqN (p j) b) (ltN (r (successor j)) (r zero))))))
.

Definition Twins : nat -> View :=
fun n j => choose (lower j n) j (minus j n)
.

Definition DigitLaw : Prop :=
allN (fun m => eachMark (fun s => allN (fun i =>
  implies (ltN i (size m s))
    (someN (fun x => both (ltN x m) (both (eqB (s x) lit) (eqN (size x s) i)))))))
.

Definition RangeLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w =>
  implies (Choices n m d w) (ltN (Serial n m d w) (Volume n m d))))))
.

Definition UniqueLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Choices n m d w) (implies (Choices n m d v)
   (iffP (eqN (Serial n m d w) (Serial n m d v))
     (allN (fun b => implies (ltN b n) (eqN (w b) (v b)))))))))))
.

Definition FillLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allN (fun z =>
  implies (ltN z (Volume n m d))
   (someMap (fun w => both (Choices n m d w) (eqN (Serial n m d w) z)))))))
.

Definition FocusLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p =>
  Focus t k (successor m) (Copies t k p) FirstOnly zero))))
.

Definition MeetLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun s =>
  implies (Fits m (Ways t k) p) (implies (eqB (s zero) off)
    (iffP (Required t k (successor m) (Copies t k p) FirstOnly zero s)
      (Hits (Ways t k) m p s))))))))
.

Definition SingleLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun s =>
  implies (Fits m (Ways t k) p)
    (iffP (Line t k m p s)
      (both (eqB (s zero) off) (both (Hits (Ways t k) m p s) (Single m p s)))))))))
.

Definition ChoiceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun a => eachMark (fun s =>
  implies (Fits m (Ways t k) p)
    (iffP (Allowed t k m p a s)
      (someMap (fun w => both (Choices (Ways t k) m (Blocks p a) w) (Shows m p w s))))))))))
.

Definition IndexLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => eachMark (fun a =>
  implies (Fits m (Ways t k) p)
    (Indexed (successor m) (Total (Ways t k) m p a)
      (Allowed t k m p a) (Page (Ways t k) m p a)))))))
.

Definition SpaceLaw : Prop :=
allN (fun m => allN (fun q => eachFamily (fun f => eachLabeling (fun page => allN (fun h =>
  implies (Indexed m q f page)
    (iffP (Lists m h f) (leN q h)))))))
.

Definition PriceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allN (fun h =>
  implies (Fits m (Ways t k) p)
    (iffP (Lists (successor m) h (Line t k m p))
      (leN (Total (Ways t k) m p AllRows) h)))))))
.

Definition MissingLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allMap (fun r =>
  implies (Fits m (Ways t k) p)
    (Indexed (successor m) (Total (Ways t k) m p (Late r))
      (Missed t k m p r) (Page (Ways t k) m p (Late r))))))))
.

Definition TallyLaw : Prop :=
allN (fun n => allN (fun m => allMap (fun p => allMap (fun r =>
  iffP (eqN (Total n m p (Late r)) zero) (Cleared n m p r)))))
.

Definition DecisionLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allMap (fun r =>
  implies (Fits m (Ways t k) p) (implies (Order (successor m) r)
    (iffP (Ends t k (successor m) (Copies t k p) r FirstOnly)
      (eqN (Total (Ways t k) m p (Late r)) zero))))))))
.

Definition ChallengeLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMap (fun p => allN (fun z => eachMark (fun s =>
  implies (Fits m (Ways t k) p)
   (implies (Page (Ways t k) m p AllRows z s)
    (both (Order (successor m) (Avoid (successor m) FirstOnly zero s))
     (both (deny (Ends t k (successor m) (Copies t k p) (Avoid (successor m) FirstOnly zero s) FirstOnly))
      (eachMark (fun u => implies (Line t k m p u)
       (iffP (deny (EarlierOne (successor m) (Avoid (successor m) FirstOnly zero s) zero u))
         (EqualOn (successor m) s u)))))))))))))
.

Definition TwinLaw : Prop :=
allN (fun n =>
  both (Fits (addN n n) n (Twins n))
    (eqN (Total n (addN n n) (Twins n) AllRows) (power n)))
.

Definition DoubleLaw : Prop :=
allN (fun t => allN (fun k => allN (fun h =>
  iffP (Lists (successor (addN (Ways t k) (Ways t k))) h
      (Line t k (addN (Ways t k) (Ways t k)) (Twins (Ways t k))))
    (leN (power (Ways t k)) h))))
.

Definition SeventeenLaw : Prop :=
allN (fun h =>
  iffP (Lists (successor (times seventeen (power four))) h
       (Line seventeen two (times seventeen (power four)) (Twins (times seventeen (power three)))))
    (leN (power (times seventeen (power three))) h))
.

Lemma size_mono s i j (l:i<=j) : size i s<=size j s.
Proof. induction l;[apply Nat.le_refl|cbn [size];lia]. Qed.

Lemma strict_size s i m (l:i<m) (p:s i=true) : size i s<size m s.
Proof.
  pose proof (size_mono s (S i) m l) as h. cbn [size] in h. rewrite p in h. lia.
Qed.

Theorem digit_law : DigitLaw.
Proof. intros m s i l. exact (BeforeGroups.find_member _ _ _ l). Qed.

Lemma step_vol n m d : Volume (S n) m d=Volume n m d * size m (d n).
Proof. reflexivity. Qed.

Lemma step_id n m d w :
    Serial (S n) m d w=Serial n m d w * size m (d n)+size (w n) (d n).
Proof. reflexivity. Qed.

Lemma shorter n m d w (h:Choices (S n) m d w) : Choices n m d w.
Proof. intros b l. apply h. unfold ltN in *. lia. Qed.

Theorem range_law : RangeLaw.
Proof.
  intros n m d w ok. unfold ltN. induction n as [|n ih];[apply Nat.lt_0_succ|].
  rewrite step_vol,step_id. specialize (ih (shorter _ _ _ _ ok)).
  destruct (ok n (Nat.lt_succ_diag_r _)) as [l v].
  pose proof (strict_size _ _ _ l v). nia.
Qed.

Lemma same_digits n m d w v (e:forall i,i<n -> w i=v i) :
    Serial n m d w=Serial n m d v.
Proof.
  induction n as [|n ih];[reflexivity|].
  rewrite !step_id,ih,e;[reflexivity|lia|intros;apply e;lia].
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros n m d w v a b. split;[|apply same_digits].
  unfold eqN,allN,implies,ltN.
  induction n as [|n ih];[intros;lia|]. intros e i l.
  rewrite !step_id in e.
  destruct (a n (Nat.lt_succ_diag_r _)) as [la ya].
  destruct (b n (Nat.lt_succ_diag_r _)) as [lb yb].
  pose proof (strict_size _ _ _ la ya).
  pose proof (strict_size _ _ _ lb yb).
  assert (x:Serial n m d w=Serial n m d v) by nia.
  destruct (Nat.eq_dec i n) as [eq|ne].
  - subst i. rewrite x in e. apply Nat.add_cancel_l in e.
    destruct (Nat.lt_trichotomy (w n) (v n)) as [l'|[q|l']];[|exact q|].
    + pose proof (strict_size _ _ _ l' ya). lia.
    + pose proof (strict_size _ _ _ l' yb). lia.
  - apply ih;[apply shorter;exact a|apply shorter;exact b|assumption|lia].
Qed.

Theorem fill_law : FillLaw.
Proof.
  intros n m d z l. unfold ltN in l. revert z l.
  induction n as [|n ih];intros z l.
  - change (z<1) in l. exists (fun _ => 0). split;[intros i hi;inversion hi|].
    change (0=z). lia.
  - rewrite step_vol in l. assert (pos:0<size m (d n)) by nia.
    destruct (ih (z/size m (d n)) ltac:(apply Nat.Div0.div_lt_upper_bound;nia)) as [w [ok idx]].
    destruct (digit_law m (d n) _ (Nat.mod_upper_bound z (size m (d n)) ltac:(lia))) as [j [hj [y r]]].
    pose (u := fun b => if Nat.eq_dec b n then j else w b).
    assert (old:forall b,b<n -> u b=w b).
    { intros b hb. unfold u. destruct (Nat.eq_dec b n);[lia|reflexivity]. }
    assert (last:u n=j).
    { unfold u. destruct (Nat.eq_dec n n);[reflexivity|lia]. }
    exists u. split.
    + intros i hi. unfold ltN,successor in hi. destruct (Nat.eq_dec i n) as [e|e].
      * subst i. rewrite last. split;assumption.
      * rewrite old;[apply ok;unfold ltN;lia|lia].
    + unfold eqN in *. rewrite step_id,(same_digits n m d u w old),last,idx,r.
      rewrite Nat.mul_comm. symmetry. apply Nat.div_mod. lia.
Qed.


Lemma copy_broad t k p a : Accept t (Copies t k p) 0 a.
Proof. intros x _ _. reflexivity. Qed.

Lemma copy_ok t k j p a :
    Accept t (Copies t k p) (S j) a <-> Accept t (Specialists t k) (p j) a.
Proof.
  unfold Accept,Sub,Support,Copies,minus,one,zero,notB,sameN,andB.
  replace (S j-1) with j by lia. reflexivity.
Qed.

Lemma sole t k m a p (l:size t a<=k) :
    Alone t k (S m) (Copies t k p) FirstOnly 0 a.
Proof.
  split;[exact l|]. split;[apply copy_broad|].
  intros j _ ne _. apply Nat.eqb_neq. exact (not_eq_sym ne).
Qed.

Theorem focus_law : FocusLaw.
Proof.
  intros t k m p. split;[|split;[apply Nat.lt_0_succ|reflexivity]]. split.
  - intros a _ _. exists 0. split;[apply Nat.lt_0_succ|]. split;[reflexivity|apply copy_broad].
  - intros i _ on. apply Nat.eqb_eq in on. change (i=0) in on. subst i.
    exists (fun _ => false). apply sole. rewrite EveryQuote.nil_size. apply Nat.le_0_l.
Qed.

Lemma allowed_group m (s:Mark) (e:s 0=false) : Group (S m) FirstOnly s.
Proof. intros [|j] _ b;[unfold eqB,lit in b;congruence|reflexivity]. Qed.

Theorem meet_law : MeetLaw.
Proof.
  intros t k m p s fit clean.
  destruct (EveryQuote.sharp_law t k) as [necessary equal].
  pose proof (touch_law _ _ _ _ _ _ s (focus_law t k m p) (allowed_group m s clean)) as h.
  split.
  - intros req b hb. destruct (necessary b hb) as [a [l [_ only]]].
    destruct (proj1 h req a (sole _ _ m _ p l)) as [[|j] [hx [on pass]]].
    + change (s 0=false) in clean. change (s 0=true) in on. congruence.
    + apply (proj2 (Nat.succ_lt_mono j m)) in hx.
      exists j. split;[exact hx|]. split;[|assumption].
      exact (eq_sym (only _ (fit _ hx) (proj1 (copy_ok _ _ _ _ _) pass))).
  - intro hit. apply h. intros a test.
    assert (gen:HitList t one Generalist a).
    { exists 0. split;[apply Nat.lt_0_succ|]. intros x hx on. reflexivity. }
    destruct (proj2 (equal a (proj1 test)) gen) as [b [hb v]].
    destruct (hit b hb) as [j [hj [e y]]].
    unfold eqN in e. subst b.
    exists (S j). split;[apply (proj1 (Nat.succ_lt_mono _ _));assumption|].
    split;[exact y|apply copy_ok;exact v].
Qed.

Lemma gate_iff t k m p s (fit:Fits m (Ways t k) p) (clean:s 0=false) :
    Gate t k (S m) (Copies t k p) FirstOnly 0 s=false <-> Hits (Ways t k) m p s.
Proof.
  exact (iff_trans (iff_sym (group_law _ _ _ _ _ _ _ (focus_law t k m p) (allowed_group _ _ clean)))
    (meet_law t k m p s fit clean)).
Qed.

Lemma clear_mark (s:Mark) j (e:s 0=false) : Erase s j 0=false.
Proof. unfold Erase. rewrite e. reflexivity. Qed.

Lemma erased_iff s i j : Erase s (S i) (S j)=true <-> s (S j)=true /\ j<>i.
Proof.
  unfold Erase,andB,notB,sameN. rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq.
  split;intros [a b];split;try assumption;lia.
Qed.

Theorem single_law : SingleLaw.
Proof.
  intros t k m p s fit. split.
  - intros [group [no each]].
    assert (clean:s 0=false).
    { destruct (s 0) eqn:e;[pose proof (group 0 (Nat.lt_0_succ _) e);discriminate|reflexivity]. }
    pose proof (proj1 (gate_iff _ _ _ _ _ fit clean) no) as hit.
    split;[assumption|]. split;[exact hit|]. intros j h lj lh same yj yh.
    destruct (Nat.eq_dec j h) as [eq|ne];[assumption|].
    pose proof (each (S j) (proj1 (Nat.succ_lt_mono _ _) lj) yj) as e.
    exfalso. enough (v:Hits (Ways t k) m p (Erase s (S j))).
    { pose proof (proj2 (gate_iff _ _ _ _ _ fit (clear_mark _ _ clean)) v) as a.
      unfold eqB,lit,successor,zero in e. congruence. }
    intros b hb. destruct (hit b hb) as [x [lx [ex yx]]].
    destruct (Nat.eq_dec x j) as [eq|neq].
    + subst x. exists h. split;[exact lh|]. split;[exact (eq_trans (eq_sym same) ex)|].
      apply erased_iff. split;[exact yh|exact (not_eq_sym ne)].
    + exists x. split;[exact lx|]. split;[exact ex|]. apply erased_iff. split;assumption.
  - intros [clean [hit single]]. split;[apply allowed_group;assumption|].
    split;[apply (proj2 (gate_iff _ _ _ _ _ fit clean));exact hit|].
    intros [|j] l on.
    + change (s 0=false) in clean. change (s 0=true) in on. congruence.
    + assert (hj:j<m) by (apply (proj2 (Nat.succ_lt_mono _ _));exact l).
      unfold eqB,lit,successor,zero.
      destruct (Gate t k (S m) (Copies t k p) FirstOnly 0 (Erase s (S j))) eqn:e;[reflexivity|].
      destruct (proj1 (gate_iff _ _ _ _ _ fit (clear_mark _ _ clean)) e _ (fit j hj))
        as [h [lh [eqv y]]].
      destruct (proj1 (erased_iff _ _ _) y) as [yh ne]. exfalso. apply ne.
      exact (single h j lh hj eqv yh on).
Qed.

Lemma blocks_iff p a j b :
    Blocks p a b j=true <-> p j=b /\ a j=true.
Proof. unfold Blocks,andB,sameN. rewrite Bool.andb_true_iff,Nat.eqb_eq. reflexivity. Qed.

Lemma read_pick n m p a w (h:Choices n m (Blocks p a) w) b (hb:b<n) :
    w b<m /\ p (w b)=b /\ a (w b)=true.
Proof. destruct (h b hb) as [l on]. split;[exact l|apply blocks_iff;exact on]. Qed.

Theorem choice_law : ChoiceLaw.
Proof.
  intros t k m p a s fit. split.
  - intros [law ok]. destruct (proj1 (single_law _ _ _ _ _ fit) law) as [clean [hit single]].
    destruct (LineItems.finite_choices _ (fun b j => j<m /\ p j=b /\ s (S j)=true) hit) as [w take].
    exists w. split.
    + intros b hb. destruct (take b hb) as [hw [e on]]. split;[exact hw|].
      apply blocks_iff. split;[exact e|exact (ok _ hw on)].
    + split;[exact clean|]. intros j hj. destruct (take (p j) (fit _ hj)) as [hw [e on]].
      split;[intro h;exact (single _ _ hw hj e on h)|]. intro h. unfold eqN in h.
      rewrite h in on. exact on.
  - intros [w [c [clean showing]]]. split.
    + apply (proj2 (single_law _ _ _ _ _ fit)). split;[exact clean|]. split.
      * intros b hb. destruct (read_pick _ _ _ _ _ c _ hb) as [hx [e _]].
        exists (w b). split;[exact hx|]. split;[exact e|apply showing;[exact hx|rewrite e;reflexivity]].
      * intros j h lj lh e y z.
        pose proof (proj1 (showing j lj) y) as x.
        pose proof (proj1 (showing h lh) z) as v. unfold eqN in *.
        rewrite e in x. congruence.
    + intros j hj on. pose proof (proj2 (proj2 (read_pick _ _ _ _ _ c _ (fit j hj)))) as ok.
      pose proof (proj1 (showing _ hj) on) as e. unfold eqN in e. rewrite e in ok. exact ok.
Qed.

Lemma compare_rows n m p w v a s u (fit:Fits m n p) (picks:Choices n m (Blocks p a) w)
    (g:Shows m p w s) (h:Shows m p v u) :
    (forall b,b<n -> w b=v b) <-> EqualOn (S m) s u.
Proof.
  destruct g as [ga gb]. destruct h as [ha hb]. split.
  - intros e [|j] hi;[exact (eq_trans ga (eq_sym ha))|].
    apply (proj2 (Nat.succ_lt_mono _ _)) in hi.
    specialize (gb j hi). specialize (hb j hi). rewrite (e (p j) (fit j hi)) in gb.
    assert (q:s (S j)=true <-> u (S j)=true) by exact (iff_trans gb (iff_sym hb)).
    change (s (S j)=u (S j)). destruct (s (S j)),(u (S j));tauto || intuition congruence.
  - intros e b l. destruct (read_pick _ _ _ _ _ picks _ l) as [j [eq _]].
    assert (on:s (S (w b))=true).
    { apply (proj2 (gb _ j)). rewrite eq. reflexivity. }
    pose proof (proj1 (hb _ j) (eq_trans (eq_sym (e _ (proj1 (Nat.succ_lt_mono _ _) j))) on)) as ev.
    rewrite eq in ev. exact (eq_sym ev).
Qed.

Lemma display m p w : exists s,Shows m p w s.
Proof.
  exists (fun i => andB (notB (sameN i 0)) (sameN (w (p (i-1))) (i-1))).
  split;[reflexivity|]. intros j _. unfold successor,eqB,lit,eqN.
  replace (S j-1) with j by lia. exact (Nat.eqb_eq _ _).
Qed.

Theorem index_law : IndexLaw.
Proof.
  intros t k m p a fit. split.
  - intros z s [w [c [e g]]]. unfold eqN in e. subst z. split;[apply range_law;exact c|].
    apply (proj2 (choice_law _ _ _ _ _ _ fit)). exists w. split;assumption.
  - split.
    + intros z l. unfold Total in l. destruct (fill_law _ _ _ z l) as [w [c e]].
      destruct (display m p w) as [s g]. exists s,w. split;[exact c|]. split;assumption.
    + split.
      * intros s valid. destruct (proj1 (choice_law _ _ _ _ _ _ fit) valid) as [w [c g]].
        exists (Serial (Ways t k) m (Blocks p a) w),w. split;[exact c|]. split;[reflexivity|exact g].
      * intros z y s u [w [c [e g]]] [v [b [x h]]]. unfold eqN in e,x. subst z y.
        exact (iff_trans (unique_law _ _ _ _ _ c b) (compare_rows _ _ _ _ _ _ _ _ fit c g h)).
Qed.

Lemma pick_rows q (page:Labeling) (h:forall i,i<q -> exists s,page i s) :
    exists v : Menu,forall i,i<q -> page i (v i).
Proof.
  induction q as [|q ih].
  - exists (fun _ _ => false). intros i hi. lia.
  - destruct (ih (fun i hi => h i ltac:(lia))) as [v use].
    destruct (h q (Nat.lt_succ_diag_r _)) as [s claim].
    exists (fun i => if Nat.eq_dec i q then s else v i).
    intros i hi. destruct (Nat.eq_dec i q);[now subst i|apply use;lia].
Qed.

Theorem space_law : SpaceLaw.
Proof.
  intros m q f page h [info [all [covered inverse]]].
  destruct (pick_rows q page all) as [v hv]. split.
  - intros [u has].
    destruct (LineItems.finite_choices q (fun i j => j<h /\ EqualOn m (v i) (u j))
      (fun i li => has _ (proj2 (info i _ (hv i li))))) as [pos use].
    apply (proj1 (RunNames.capacity_law _ _)). exists pos. split.
    + intros i l. exact (proj1 (use i l)).
    + apply (proj2 (RunNames.label_law _ _)). intros i j li lj e.
      apply (proj2 (inverse i j _ _ (hv i li) (hv j lj))). intros x lx.
      pose proof (proj2 (use i li) x lx) as a. pose proof (proj2 (use j lj) x lx) as b.
      unfold eqB,eqN in *. congruence.
  - intro price. exists v. intros s valid. destruct (covered s valid) as [i hi].
    pose proof (proj1 (info _ _ hi)) as l.
    exists i. split;[exact (Nat.lt_le_trans _ _ _ l price)|].
    exact (proj1 (inverse _ _ _ _ hi (hv _ l)) eq_refl).
Qed.

Lemma specialize_index m q f g page
    (h:Indexed m q f page) (e:forall s,f s <-> g s) : Indexed m q g page.
Proof.
  destruct h as [info [all [covered inverse]]].
  split.
  - intros i s hs. split;[exact (proj1 (info _ _ hs))|exact (proj1 (e s) (proj2 (info _ _ hs)))].
  - split;[assumption|]. split;[intros s ok;exact (covered s (proj2 (e s) ok))|assumption].
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros t k m p h fit. apply (space_law _ _ _ (Page (Ways t k) m p AllRows) h).
  apply (specialize_index _ _ _ _ _ (index_law t k m p AllRows fit)).
  intro s. split;[intros [a b];exact a|intro x;split;[exact x|intros j l on;reflexivity]].
Qed.

Lemma late_iff m r (s:Mark) :
    (forall j,j<m -> s (S j)=true -> Late r j=true) <-> ~EarlierOne (S m) r 0 s.
Proof.
  split.
  - intros h [[|j] [l [y t]]];[exact (Nat.lt_irrefl _ t)|].
    specialize (h j (proj2 (Nat.succ_lt_mono _ _) l) y).
    unfold Late,lower,notB,successor,zero in h.
    apply Bool.negb_true_iff,Nat.ltb_ge in h. unfold ltN in t. lia.
  - intros no j hj on. unfold Late,lower,notB,successor,zero.
    apply Bool.negb_true_iff,Nat.ltb_ge,Nat.nlt_ge. intro l. apply no.
    exists (S j). split;[apply (proj1 (Nat.succ_lt_mono _ _));assumption|]. split;assumption.
Qed.

Theorem missing_law : MissingLaw.
Proof.
  intros t k m p r fit. apply (specialize_index _ _ _ _ _ (index_law t k m p (Late r) fit)).
  intro s. split.
  - intros [a b]. split;[exact a|exact (proj1 (late_iff m r s) b)].
  - intros [a b]. split;[exact a|exact (proj2 (late_iff m r s) b)].
Qed.

Lemma empty_iff m s : size m s=0 <-> forall i,i<m -> s i=false.
Proof.
  split.
  - intros z i hi. destruct (s i) eqn:e;[pose proof (strict_size _ _ _ hi e);lia|reflexivity].
  - intro no. induction m as [|m ih];[reflexivity|]. cbn [size].
    rewrite ih,no;[reflexivity|lia|intros;apply no;lia].
Qed.

Theorem tally_law : TallyLaw.
Proof.
  intros n m p r. unfold Total,Cleared,someN,both,ltN,allN,implies,successor,eqN,zero.
  induction n as [|n ih].
  - split;[discriminate|intros [b [l h]];lia].
  - rewrite step_vol,Nat.eq_mul_0,ih,empty_iff. split.
    + intros [[b [hb y]]|empty].
      * exists b. split;[lia|assumption].
      * exists n. split;[lia|]. intros j hj e.
        specialize (empty j hj). unfold Blocks,sameN,andB,Late,lower,successor,zero,notB in empty.
        rewrite e,Nat.eqb_refl,Bool.andb_true_l in empty.
        apply Bool.negb_false_iff,Nat.ltb_lt in empty. exact empty.
    + intros [b [hb y]]. destruct (Nat.eq_dec b n) as [eq|ne];[right|left;exists b;split;[lia|exact y]].
      subst b. intros j l. unfold Blocks,sameN,andB,Late,lower,successor,zero,notB.
      destruct (p j =? n) eqn:e;[|reflexivity]. apply Nat.eqb_eq in e.
      rewrite (proj2 (Nat.ltb_lt _ _) (y j l e)). reflexivity.
Qed.

Theorem decision_law : DecisionLaw.
Proof.
  intros t k m p r fit ord.
  destruct (missing_law t k m p r fit) as [info [all [covered _]]].
  pose proof (complete_law _ _ _ _ _ _ (proj1 (focus_law t k m p)) ord) as bridge.
  split.
  - intro works. destruct (Nat.eq_dec (Total (Ways t k) m p (Late r)) 0) as [ok|ne];[exact ok|].
    destruct (all 0 ltac:(unfold ltN;lia)) as [s has].
    destruct (proj2 (info _ _ has)) as [rule bad]. exfalso. apply bad.
    exact (proj1 bridge works 0 (Nat.lt_0_succ _) eq_refl s rule).
  - intro free. apply (proj2 bridge). intros i _ on s law.
    apply Nat.eqb_eq in on. change (i=0) in on. subst i.
    destruct (BeforeGroups.early_dec (S m) r 0 s) as [yes|bad];[exact yes|].
    destruct (covered s (conj law bad)) as [z atZ].
    pose proof (proj1 (info _ _ atZ)) as l. unfold ltN,eqN,zero in *. lia.
Qed.

Theorem challenge_law : ChallengeLaw.
Proof.
  intros t k m p z s fit page.
  pose proof (focus_law t k m p) as focus.
  pose proof (proj1 (proj2 (proj1 (index_law t k m p AllRows fit) z s page))) as law.
  pose proof (avoid_law _ _ _ _ _ _ _ focus (proj1 law)) as avoid.
  split;[exact (proj1 avoid)|]. split;[exact (removal_law _ _ _ _ _ _ _ focus law)|].
  intros u other.
  pose proof (proj2 (group_law _ _ _ _ _ _ _ focus (proj1 other)) (proj1 (proj2 other))) as req.
  split.
  - intros absent j l.
    destruct (one_law _ _ _ _ _ _ _ _ _ focus law (proj1 (proj2 focus))
      (proj2 (proj2 focus)) (proj1 other) req absent) as [_ eq].
    exact (eq_sym (eq j l)).
  - intros e [j [l [on early]]]. apply (proj1 (proj2 avoid)).
    exists j. split;[exact l|]. split;[exact (eq_trans (e _ l) on)|exact early].
Qed.

Lemma key_first_half n j (l:j<n) : Twins n j=j.
Proof. unfold Twins,choose,lower. rewrite (proj2 (Nat.ltb_lt _ _) l). reflexivity. Qed.

Lemma key_second_half n j : Twins n (n+j)=j.
Proof.
  unfold Twins,choose,lower,minus. rewrite (proj2 (Nat.ltb_ge (n+j) n) ltac:(lia)). lia.
Qed.

Lemma double_size n b (l:b<n) : size (n+n) (Blocks (Twins n) AllRows b)=2.
Proof.
  pose (q:=Blocks (Twins n) AllRows b).
  assert (initial:forall h,h<=n -> size h q=(if b<?h then 1 else 0)).
  { induction h as [|h ih];[intros;reflexivity|]. intro v.
    cbn [size]. rewrite ih by lia.
    assert (e:q h=(h=?b)).
    { unfold q,Blocks,andB,AllRows,lit,sameN. rewrite key_first_half,Bool.andb_true_r;[reflexivity|lia]. }
    rewrite e. destruct (b<?h) eqn:a,(h=?b) eqn:c,(b<?S h) eqn:d;
      apply Nat.ltb_lt in a || apply Nat.ltb_ge in a;
      apply Nat.ltb_lt in d || apply Nat.ltb_ge in d;
      apply Nat.eqb_eq in c || apply Nat.eqb_neq in c;lia. }
  assert (last:forall h,size (n+h) q=1+(if b<?h then 1 else 0)).
  { induction h as [|h ih].
    - rewrite Nat.add_0_r,initial,(proj2 (Nat.ltb_lt _ _) l);[reflexivity|lia].
    - rewrite Nat.add_succ_r. cbn [size]. rewrite ih.
      assert (e:q (n+h)=(h=?b)).
      { unfold q,Blocks,andB,AllRows,lit,sameN. rewrite key_second_half,Bool.andb_true_r. reflexivity. }
      rewrite e. destruct (b<?h) eqn:a,(h=?b) eqn:c,(b<?S h) eqn:d;
        apply Nat.ltb_lt in a || apply Nat.ltb_ge in a;
        apply Nat.ltb_lt in d || apply Nat.ltb_ge in d;
        apply Nat.eqb_eq in c || apply Nat.eqb_neq in c;lia. }
  specialize (last n). rewrite (proj2 (Nat.ltb_lt _ _) l) in last. exact last.
Qed.

Theorem twin_law : TwinLaw.
Proof.
  intro n. split.
  - intros j l. unfold ltN,addN,Twins,choose,lower,minus in *.
    destruct (j<?n) eqn:e;[apply Nat.ltb_lt in e|apply Nat.ltb_ge in e];lia.
  - assert (cost:forall i,i<=n -> Volume i (n+n) (Blocks (Twins n) AllRows)=2^i).
    { induction i as [|i ih];[intros;reflexivity|]. intro l.
      rewrite step_vol,ih,double_size,Nat.pow_succ_r by lia. apply Nat.mul_comm. }
    exact (cost n (Nat.le_refl _)).
Qed.

Theorem double_law : DoubleLaw.
Proof.
  intros t k h. destruct (twin_law (Ways t k)) as [fit count].
  unfold eqN in count. rewrite <- count. exact (price_law t k _ _ h fit).
Qed.

(* Keep the width symbolic, including when testing an off-by-one claim. *)
Local Opaque power.

Theorem seventeen_law : SeventeenLaw.
Proof.
  intro h. pose proof (proj1 EveryQuote.example_law) as e. unfold eqN in e.
  pose proof (double_law seventeen two h) as q. rewrite e in q.
  assert (width:addN (times seventeen (power three)) (times seventeen (power three))
      = times seventeen (power four)).
  { change (seventeen * power three + seventeen * power three =
         seventeen * power (successor three)).
    rewrite <- Nat.mul_add_distr_l. exact (f_equal (Nat.mul seventeen) (eq_sym (proj2 RunNames.radix_law three))). }
  rewrite width in q. set (amount := power (times seventeen (power three))) in *.
  clearbody amount. exact q.
Qed.
