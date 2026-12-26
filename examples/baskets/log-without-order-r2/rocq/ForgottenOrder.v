From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime OmissionClock MissingFactors.

Fixpoint sumTo (n:nat) (g:View) : nat :=
  match n with 0 => 0 | S u => sumTo u g + g u end.

Fixpoint countFold (op:nat -> (Mark -> nat) -> Mark -> nat) (n:nat) (s:Mark) {struct n} : nat :=
  match n with 0 => 1 | S u => op u (countFold op u) s end.

Fixpoint pathFold (op:(Mark -> View -> Prop) -> Mark -> View -> Prop) (n:nat) (s:Mark) (w:View) {struct n} : Prop :=
  match n with 0 => True | S u => op (pathFold op u) s w end.

Fixpoint rankFold (op:nat -> (Mark -> View -> nat) -> Mark -> View -> nat) (n:nat) (s:Mark) (w:View) {struct n} : nat :=
  match n with 0 => 0 | S u => op u (rankFold op u) s w end.

Definition Rule := Mark -> Mark.
Definition allRule (p:Rule -> Prop) := forall g,p g.

Definition Fresh : Mark :=
fun _ => lit
.

Definition Take : Mark -> nat -> Mark :=
fun s i j => andB (s j) (notB (sameN i j))
.

Definition Tail : View -> View :=
fun w i => w (successor i)
.

Definition Branch : Rule -> (Mark -> nat) -> Mark -> View :=
fun g cost s i => choose (g s i) (cost (Take s i)) zero
.

Definition Tree : nat -> Rule -> nat -> Mark -> nat :=
fun m g => countFold (fun _ cost s => sumTo m (Branch g cost s))
.

Definition Path : nat -> Rule -> nat -> Mark -> View -> Prop :=
fun m g => pathFold (fun rest s w =>
  both (ltN (w zero) m) (both (eqB (g s (w zero)) lit)
    (rest (Take s (w zero)) (Tail w))))
.

Definition Number : nat -> Rule -> nat -> Mark -> View -> nat :=
fun m g => rankFold (fun q lab s w =>
  addN (sumTo (w zero) (Branch g (Tree m g q) s))
    (lab (Take s (w zero)) (Tail w)))
.

Definition Live : Mark -> Mark -> Mark :=
fun f s i => orB (f i) (s i)
.

Definition Required : nat -> nat -> nat -> Menu -> Mark -> Rule :=
fun t k m d f s i => andB (s i) (andB (f i) (Lock t k m d (Live f s) i))
.

Definition Drops : Mark -> Rule :=
fun f s i => andB (s i) (notB (f i))
.

Definition AllowedNext : nat -> nat -> nat -> Menu -> Mark -> Rule :=
fun t k m d f s i => orB (Drops f s i) (Required t k m d f s i)
.

Definition Full : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark -> nat :=
fun t k m d f => Tree m (AllowedNext t k m d f)
.

Definition Contains : nat -> Mark -> Mark -> Prop :=
fun m f s => EveryQuote.Sub m f s
.

Definition Denom : nat -> nat -> nat -> Menu -> Mark -> nat :=
fun t k m d s => size m (Free t k m d s)
.

Definition Jump : nat -> nat -> nat -> Menu -> Mark -> nat -> Mark -> nat :=
fun t k m d f => countFold (fun q cost s =>
  choose (sameN (Denom t k m d s) zero)
    (Factorial (successor q))
    (quotient (times (successor q) (sumTo m (Branch (Drops f) cost s)))
      (Denom t k m d s)))
.

Definition Clock : nat -> View -> View -> Prop :=
fun m w r => both (Order m r) (allN (fun i => implies (ltN i m)
  (both (ltN (w i) m) (eqN (r (w i)) i))))
.

Definition Explains : nat -> nat -> nat -> Menu -> Mark -> View -> Prop :=
fun t k m d f w => someMap (fun r =>
  both (Clock m w r) (Ends t k m d r f))
.

Definition Start : nat -> nat -> nat -> Menu -> Mark -> View -> nat :=
fun t k m d f => Number m (AllowedNext t k m d f) m Fresh
.

Definition Total : nat -> nat -> nat -> Menu -> Mark -> nat :=
fun t k m d f => Jump t k m d f m Fresh
.

Definition Checked : nat -> nat -> nat -> Menu -> Mark -> bool :=
fun t k m d f => notB (anyIndex m (fun i =>
  andB (notB (f i)) (Lock t k m d f i)))
.

Definition Answer : nat -> nat -> nat -> Menu -> Mark -> nat :=
fun t k m d f => choose (Checked t k m d f) (Total t k m d f) zero
.

Definition RangeLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allMap (fun w =>
  implies (Path m g q s w) (ltN (Number m g q s w) (Tree m g q s)))))))
.

Definition DisjointLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allMap (fun w =>
  allMap (fun v =>
  implies (Path m g q s w) (implies (Path m g q s v)
    (implies (eqN (Number m g q s w) (Number m g q s v)) (Agree q w v)))))))))
.

Definition LabelLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allN (fun z =>
  implies (ltN z (Tree m g q s)) (someMap (fun w =>
    both (Path m g q s w) (eqN (Number m g q s w) z))))))))
.

Definition ClockLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun w =>
  implies (Path m (AllowedNext t k m d f) m Fresh w)
    (someMap (fun r => Clock m w r))))))))
.

Definition WalkLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun w =>
  implies (Covers t k m d f)
    (iffP (Path m (AllowedNext t k m d f) m Fresh w) (Explains t k m d f w))))))))
.

Definition ForcedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun q => eachMark (fun s => allN (fun i =>
  implies (eqN (size m s) (successor q)) (implies (ltN i m)
    (implies (eqB (Required t k m d f s i) lit)
      (eqN (Full t k m d f (successor q) s)
        (times (successor q) (Full t k m d f q (Take s i))))))))))))))
.

Definition SplitLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (eqN (size m s) (addN (Denom t k m d s) (size m (Required t k m d f s)))))))))))
.

Definition RecurrenceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun q => eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (implies (eqN (size m s) (successor q))
      (eqN (times (Denom t k m d s) (Full t k m d f (successor q) s))
        (times (successor q) (sumTo m (Branch (Drops f) (Full t k m d f q) s)))))))))))))
.

Definition StopLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (implies (eqN (Denom t k m d s) zero)
      (eqN (Full t k m d f (size m s) s) (Factorial (size m s)))))))))))
.

Definition JumpLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun q => eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (implies (eqN (size m s) q)
      (eqN (Jump t k m d f q s) (Full t k m d f q s)))))))))))
.

Definition TotalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (Covers t k m d f) (eqN (Total t k m d f)
    (Tree m (AllowedNext t k m d f) m Fresh)))))))
.

Definition IndexLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (Covers t k m d f)
    (both (allMap (fun w => implies (Explains t k m d f w)
      (ltN (Start t k m d f w) (Total t k m d f))))
      (allN (fun z => implies (ltN z (Total t k m d f))
        (someMap (fun w => both (Explains t k m d f w)
          (both (eqN (Start t k m d f w) z)
            (allMap (fun v => implies (Explains t k m d f v)
              (implies (eqN (Start t k m d f v) z) (Agree m w v)))))))))))))))
.

Definition PositiveLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (Covers t k m d f)
    (iffP (ltN zero (Total t k m d f)) (FinalOnly t k m d f)))))))
.

Definition UncoveredLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (deny (Covers t k m d f))
    (allMap (fun w => deny (Explains t k m d f w))))))))
.

Definition GuardLaw : Prop :=
both (deny (Covers zero zero one Generalist (fun _ => off)))
    (eqN (Total zero zero one Generalist (fun _ => off)) one)
.

Definition SameLabelLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allMap (fun w =>
  allMap (fun v =>
  implies (Agree q w v) (eqN (Number m g q s w) (Number m g q s v))))))))
.

Definition CheckLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (eqB (Checked t k m d f) lit) (Covers t k m d f))))))
.

Definition AnswerLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  both (allMap (fun w => implies (Explains t k m d f w)
    (ltN (Start t k m d f w) (Answer t k m d f))))
    (allN (fun z => implies (ltN z (Answer t k m d f))
      (someMap (fun w => both (Explains t k m d f w)
        (both (eqN (Start t k m d f w) z)
          (allMap (fun v => implies (Explains t k m d f v)
            (implies (eqN (Start t k m d f v) z) (Agree m w v))))))))))))))
.

Definition ExistsLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (ltN zero (Answer t k m d f)) (FinalOnly t k m d f))))))
.

Lemma add_prefix i m f (h:i<=m) : sumTo i f<=sumTo m f.
Proof.
  induction m as [|m ih];[assert (i=0) by lia;subst i;lia|].
  destruct (Nat.eq_dec i (S m));[subst;lia|].
  specialize (ih ltac:(lia)). cbn [sumTo]. lia.
Qed.

Lemma prefix_strict i j f (h:i<j) : sumTo i f + f i<=sumTo j f.
Proof. exact (add_prefix (S i) j f h). Qed.

Lemma convert m f z (hz:z<sumTo m f) :
  exists i,i<m /\ sumTo i f<=z /\ z<sumTo i f+f i.
Proof.
  induction m as [|m ih];cbn [sumTo] in hz;[lia|].
  destruct (Nat.lt_ge_cases z (sumTo m f)) as [l|l].
  - destruct (ih l) as [i [hi p]]. exists i. split;[lia|assumption].
  - exists m. lia.
Qed.

Lemma tree_step m g q s :
    Tree m g (S q) s=sumTo m (Branch g (Tree m g q) s).
Proof. reflexivity. Qed.

Lemma number_step m g q s w :
    Number m g (S q) s w=sumTo (w 0) (Branch g (Tree m g q) s)+
      Number m g q (Take s (w 0)) (Tail w).
Proof. reflexivity. Qed.

Lemma path_step m g q s w :
    Path m g (S q) s w <-> w 0<m /\ g s (w 0)=true /\ Path m g q (Take s (w 0)) (Tail w).
Proof. reflexivity. Qed.

Lemma path_range m g q s w (x:Path m g q s w) : Number m g q s w<Tree m g q s.
Proof.
  revert s w x. induction q as [|q ih];intros s w x;[apply Nat.lt_0_succ|].
  apply path_step in x. destruct x as [hi [on r]]. specialize (ih _ _ r).
  pose proof (prefix_strict _ _ (Branch g (Tree m g q) s) hi) as cap.
  assert (price:Branch g (Tree m g q) s (w 0)=Tree m g q (Take s (w 0))).
  { unfold Branch,choose. rewrite on. reflexivity. }
  change (sumTo (w 0) (Branch g (Tree m g q) s)+Branch g (Tree m g q) s (w 0)<=
    sumTo m (Branch g (Tree m g q) s)) in cap.
  rewrite price in cap. rewrite number_step,tree_step.
  refine (Nat.lt_le_trans _ _ _ _ cap). apply Nat.add_lt_mono_l. exact ih.
Qed.

Theorem range_law : RangeLaw.
Proof. intros m g q s w a. exact (path_range _ _ _ _ _ a). Qed.

Lemma contains_label m g q s w (x:Path m g (S q) s w) :
    sumTo (w 0) (Branch g (Tree m g q) s)<=Number m g (S q) s w /\
    Number m g (S q) s w < sumTo (w 0) (Branch g (Tree m g q) s) + Branch g (Tree m g q) s (w 0).
Proof.
  apply path_step in x. destruct x as [_ [on r]].
  rewrite number_step. split;[lia|]. apply Nat.add_lt_mono_l.
  unfold Branch,choose. rewrite on. exact (path_range _ _ _ _ _ r).
Qed.

Theorem disjoint_law : DisjointLaw.
Proof.
  intros m g q. induction q as [|q ih];intros s w v yw yv e.
  - intros i l. unfold ltN in l. lia.
  - pose proof (contains_label _ _ _ _ _ yw) as lw.
    pose proof (contains_label _ _ _ _ _ yv) as lv.
    unfold eqN in e. assert (first:w 0=v 0).
    { destruct (Nat.lt_trichotomy (w 0) (v 0)) as [a|[a|a]];[|assumption|];
        pose proof (prefix_strict _ _ (Branch g (Tree m g q) s) a);lia. }
    apply path_step in yw,yv. destruct yw as [_ [_ a]]. destruct yv as [_ [_ b]].
    change (Path m g q (Take s (w 0)) (Tail w)) in a.
    change (Path m g q (Take s (v 0)) (Tail v)) in b.
    rewrite !number_step,first in e. rewrite first in a.
    intros [|i] hi;[exact first|].
    exact (ih _ _ _ a b (proj1 (Nat.add_cancel_l _ _ _) e) i (proj2 (Nat.succ_lt_mono _ _) hi)).
Qed.

Theorem label_law : LabelLaw.
Proof.
  intros m g q. induction q as [|q ih];intros s z l.
  - change (z<1) in l. assert (z=0) by lia. subst z.
    exists (fun _ => 0). split;[exact I|reflexivity].
  - set (cost:=Branch g (Tree m g q) s).
    destruct (convert m cost z l) as [i [hi [low high]]].
    assert (on:g s i=true).
    { destruct (g s i) eqn:e;[reflexivity|].
      assert (cost i=0) by (unfold cost,Branch,choose;rewrite e;reflexivity). lia. }
    assert (p:cost i=Tree m g q (Take s i)) by (unfold cost,Branch,choose;rewrite on;reflexivity).
    destruct (ih (Take s i) (z-sumTo i cost) ltac:(unfold ltN;lia)) as [v [x num]].
    set (w:=fun a => match a with 0 => i | S j => v j end).
    exists w. split.
    + apply path_step. exact (conj hi (conj on x)).
    + unfold eqN in num|-*. rewrite number_step.
      change (sumTo i cost+Number m g q (Take s i) v=z). lia.
Qed.

Lemma invert m r (ord:Order m r) : exists w,Clock m w r /\ Clock m r w.
Proof.
  assert (haveIndex:forall i,i<m -> exists j,j<m /\ r j=i).
  { intros i hi. exact (MissingFactors.onto m r ord i hi). }
  destruct (finite_pick (fun i j => j<m /\ r j=i) m haveIndex) as [w req].
  exists w. split;[exact (conj ord req)|]. split.
  - split.
    + intros i hi. exact (proj1 (req i hi)).
    + intros i j hi hj e. unfold eqN in e|-*.
      exact (eq_trans (eq_sym (proj2 (req i hi))) (eq_trans (f_equal r e) (proj2 (req j hj)))).
  - intros i hi. pose proof (proj1 ord i hi) as h. split;[exact h|].
    exact (proj2 ord _ _ (proj1 (req _ h)) hi (proj2 (req _ h))).
Qed.

Lemma allowed_pending t k m d f s i (y:AllowedNext t k m d f s i=true) : s i=true.
Proof.
  unfold AllowedNext,Drops,Required,andB,orB in y.
  destruct (s i);[reflexivity|discriminate].
Qed.

Lemma entries t k m q d f s w (run:Path m (AllowedNext t k m d f) q s w) :
    (forall i,i<q -> w i<m /\ s (w i)=true) /\ Separate q w.
Proof.
  revert s w run. induction q as [|q ih];intros s w run.
  - split;[intros;lia|intros i j hi;unfold ltN in hi;lia].
  - destruct (proj1 (path_step _ _ _ _ _) run) as [h [p more]].
    destruct (ih _ _ more) as [inTail sep].
    assert (later:forall i,i<q -> w (S i)<m /\ s (w (S i))=true /\ w 0<>w (S i)).
    { intros i l. specialize (inTail i l).
      change (w (S i)<m /\ Take s (w 0) (w (S i))=true) in inTail.
      unfold Take,andB,notB,sameN in inTail.
      rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq in inTail. exact inTail. }
    split.
    + intros [|i] hi.
      * exact (conj h (allowed_pending _ _ _ _ _ _ _ p)).
      * destruct (later i ltac:(lia)) as [x [y z]]. exact (conj x y).
    + intros [|i] [|j] hi hj e;unfold ltN in hi,hj.
      * reflexivity.
      * exfalso. exact (proj2 (proj2 (later j ltac:(lia))) e).
      * exfalso. exact (proj2 (proj2 (later i ltac:(lia))) (eq_sym e)).
      * exact (f_equal S (sep i j ltac:(unfold ltN;lia) ltac:(unfold ltN;lia) e)).
Qed.

Theorem clock_law : ClockLaw.
Proof.
  intros t k m d f w run.
  destruct (entries t k m m d f Fresh w run) as [good sep].
  assert (order:Order m w) by (split;[intros i hi;exact (proj1 (good i hi))|exact sep]).
  destruct (invert m w order) as [r [_ cert]]. exists r. exact cert.
Qed.

Definition reason t k m d (f:Mark) r i :=
  f i=true -> exists a,Timely t k m d r f i a.

Lemma at_decision t k m d f s (r:View) i (hi:i<m) (pending:forall x,x<m -> (s x=true <-> r i<=r x)) :
    AllowedNext t k m d f s i=true <-> reason t k m d f r i.
Proof.
  pose proof (proj2 (pending i hi) (Nat.le_refl _)) as on.
  assert (prior:forall j,j<m -> (Live f s j=false <-> f j=false /\ r j<r i)).
  { intros j hj. specialize (pending j hj).
    unfold Live,orB. destruct (s j).
    - rewrite Bool.orb_true_r. pose proof (proj1 pending eq_refl). split;[discriminate|intros [_ h];lia].
    - rewrite Bool.orb_false_r. assert (r j<r i).
      { destruct (Nat.lt_ge_cases (r j) (r i)) as [a|a];[exact a|].
        pose proof (proj2 pending a). discriminate. }
      tauto. }
  unfold AllowedNext,Drops,Required,orB,andB,notB,reason.
  rewrite on. destruct (f i) eqn:e.
  - cbn [negb andb orb]. split.
    + intros y _u. destruct (proj1 (lock_law _ _ _ _ _ _) y) as [a [l [u only]]].
      exists a. split.
      * split;[exact l|]. split;[exact u|].
        intros j hj ne pass. exact (proj1 (proj1 (prior _ hj) (only j hj ne pass))).
      * intros j hj ne pass. exact (proj2 (proj1 (prior _ hj) (only j hj ne pass))).
    + intro good. destruct (good eq_refl) as [a [[l [u old]] time]].
      apply (proj2 (lock_law _ _ _ _ _ _)). exists a. split;[assumption|]. split;[assumption|].
      intros j hj ne pass. apply prior;[exact hj|]. split;[apply old|apply time];assumption.
  - split;[intros _a no;discriminate|intro;reflexivity].
Qed.

Lemma suffix t k m d f r (ord:Order m r) q p (w:View) (s:Mark)
    (pending:forall x,x<m -> (s x=true <-> p<=r x))
    (seq:forall i,i<q -> w i<m /\ r (w i)=p+i) :
    Path m (AllowedNext t k m d f) q s w <-> forall i,i<q -> reason t k m d f r (w i).
Proof.
  revert p w s pending seq. induction q as [|q ih];intros p w s pending seq.
  - split;[intros _ i hi;lia|exact (fun _ => I)].
  - destruct (seq 0 ltac:(lia)) as [hi rank]. rewrite Nat.add_0_r in rank.
    assert (step:AllowedNext t k m d f s (w 0)=true <-> reason t k m d f r (w 0)).
    { apply at_decision;[assumption|]. rewrite rank. exact pending. }
    assert (next:forall x,x<m -> (Take s (w 0) x=true <-> S p<=r x)).
    { intros x hx. unfold Take,andB,notB,sameN.
      rewrite Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,(pending x hx).
      assert (eq:w 0=x <-> r x=p).
      { split;[intro e;subst x;exact rank|]. intro e. exact (proj2 ord _ _ hi hx (eq_trans rank (eq_sym e))). }
      lia. }
    assert (tail:forall i,i<q -> Tail w i<m /\ r (Tail w i)=S p+i).
    { intros i l. unfold Tail,successor. destruct (seq (S i) ltac:(lia)). split;lia. }
    pose proof (ih (S p) _ _ next tail) as rest.
    rewrite path_step,step,rest. split.
    + intros [_ [u v]] [|i] l;[exact u|exact (v i ltac:(lia))].
    + intro y. split;[exact hi|]. split;[apply y;lia|].
      intros i l. exact (y (S i) ltac:(lia)).
Qed.

Theorem walk_law : WalkLaw.
Proof.
  intros t k m d f w cover.
  assert (bridge:forall r,Clock m w r ->
    (Path m (AllowedNext t k m d f) m Fresh w <-> forall i,i<m -> reason t k m d f r (w i))).
  { intros r [ord dir]. apply (suffix _ _ _ _ _ _ ord _ 0).
    - intros x hx. split;[intro;lia|intro;reflexivity].
    - exact dir. }
  split.
  - intro run. destruct (clock_law _ _ _ _ _ _ run) as [r clock].
    pose proof (proj1 (bridge r clock) run) as all.
    exists r. split;[exact clock|]. destruct clock as [ord dir].
    apply (proj2 (receipt_law _ _ _ _ _ _ ord)). split;[assumption|].
    intros j hj. pose proof (proj1 ord j hj) as l.
    assert (inv:w (r j)=j) by exact (proj2 ord _ _ (proj1 (dir _ l)) hj (proj2 (dir _ l))).
    rewrite <- inv. exact (all _ l).
  - intros [r [clock done]]. apply (proj2 (bridge r clock)).
    destruct clock as [ord dir]. intros i hi.
    exact (proj2 (proj1 (receipt_law _ _ _ _ _ _ ord) done) _ (proj1 (dir i hi))).
Qed.

Lemma sum_eq n (a b:View) (h:forall i,i<n -> a i=b i) : sumTo n a=sumTo n b.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [sumTo]. rewrite (h n (Nat.lt_succ_diag_r n)),ih;
  [reflexivity|intros;apply h;lia].
Qed.

Lemma sum_pair n a b :
    sumTo n (fun i => a i+b i)=sumTo n a+sumTo n b.
Proof. induction n;cbn [sumTo];lia. Qed.

Lemma sum_scale n p a : sumTo n (fun i => p*a i)=p*sumTo n a.
Proof. induction n;cbn [sumTo];nia. Qed.

Lemma unit_sum n x p :
    sumTo n (fun i => if i=?x then p else 0)=(if x<?n then p else 0).
Proof.
  induction n as [|n ih];cbn [sumTo].
  - destruct (Nat.ltb_spec0 x 0);lia.
  - rewrite ih. destruct (Nat.ltb_spec0 x n),(Nat.ltb_spec0 x (S n)),(Nat.eqb_spec n x);lia.
Qed.

Lemma as_sum m (s:Mark) p :
    sumTo m (fun i => if s i then p else 0)=size m s*p.
Proof.
  induction m as [|m ih];[reflexivity|]. cbn [size sumTo]. destruct (s m);nia.
Qed.

Lemma take_size m i s (hi:i<m) (yes:s i=true) : S (size m (Take s i))=size m s.
Proof.
  assert (eq:sumTo m (fun j => (if Take s i j then 1 else 0)+(if j=?i then 1 else 0))=
      sumTo m (fun j => if s j then 1 else 0)).
  { apply sum_eq. intros j hj. unfold Take,andB,sameN,notB.
    destruct (Nat.eq_dec j i) as [->|ne].
    - rewrite yes,Nat.eqb_refl. reflexivity.
    - rewrite (proj2 (Nat.eqb_neq _ _) ne),(proj2 (Nat.eqb_neq i j) ltac:(lia)).
      destruct (s j);reflexivity. }
  rewrite (sum_pair m (fun j => if Take s i j then 1 else 0) (fun j => if j=?i then 1 else 0)),
    unit_sum,!as_sum,(proj2 (Nat.ltb_lt _ _) hi) in eq.
  lia.
Qed.

Lemma taken s i : Take s i i=false.
Proof. unfold Take,sameN,andB. rewrite Nat.eqb_refl. destruct (s i);reflexivity. Qed.

Lemma skipped i j s (ne:i<>j) : Take s i j=s j.
Proof.
  unfold Take,sameN,andB. rewrite (proj2 (Nat.eqb_neq _ _) ne). destruct (s j);reflexivity.
Qed.

Lemma lock_shrink t k m d s a i (incl:forall j,j<m -> s j=false -> a j=false)
    (req:Lock t k m d s i=true) : Lock t k m d a i=true.
Proof.
  destruct (proj1 (lock_law _ _ _ _ _ _) req) as [u [l [ok old]]].
  apply (proj2 (lock_law _ _ _ _ _ _)). exists u. split;[assumption|]. split;[assumption|].
  intros j hj ne h. exact (incl j hj (old _ hj ne h)).
Qed.

Lemma lock_same t k m d s a i (eq:forall j,j<m -> s j=a j) :
    Lock t k m d s i=Lock t k m d a i.
Proof.
  destruct (Lock t k m d s i) eqn:x,(Lock t k m d a i) eqn:y;try reflexivity.
  - pose proof (lock_shrink t k m d s a i ltac:(intros j hj;rewrite (eq j hj);trivial) x). congruence.
  - pose proof (lock_shrink t k m d a s i ltac:(intros j hj;rewrite (eq j hj);trivial) y). congruence.
Qed.

Lemma persist t k m d f s i j (ne:i<>j) (req:Required t k m d f s i=true) :
    Required t k m d f (Take s j) i=true.
Proof.
  unfold Required,andB in req|-*. rewrite skipped by lia.
  repeat rewrite Bool.andb_true_iff in req|-*. destruct req as [p [q u]].
  split;[assumption|]. split;[assumption|]. refine (lock_shrink _ _ _ _ _ _ _ _ u).
  intros x hx e. unfold Live,orB,Take,andB in *.
  apply Bool.orb_false_iff in e. destruct e as [a b]. now rewrite a,b.
Qed.

Lemma ignore t k m d f s i j (yes:f i=true) (ne:i<>j) :
    AllowedNext t k m d f (Take s i) j=AllowedNext t k m d f s j.
Proof.
  assert (live:forall x,x<m -> Live f (Take s i) x=Live f s x).
  { intros x hx. unfold Live,orB.
    destruct (Nat.eq_dec i x) as [->|l];[rewrite yes|rewrite skipped by exact l];reflexivity. }
  unfold AllowedNext,Drops,Required. rewrite (lock_same t k m d _ _ j live),skipped by assumption. reflexivity.
Qed.

Lemma full_step t k m d f q s :
    Full t k m d f (S q) s=sumTo m (Branch (AllowedNext t k m d f) (Full t k m d f q) s).
Proof. reflexivity. Qed.

Lemma full_same t k m d f q s a (eq:forall j,j<m -> s j=a j) :
    Full t k m d f q s=Full t k m d f q a.
Proof.
  revert s a eq. induction q as [|q ih];intros s a eq;[reflexivity|].
  rewrite !full_step. apply sum_eq. intros i hi.
  assert (live:forall x,x<m -> Live f s x=Live f a x).
  { intros x hx. unfold Live. rewrite eq by assumption. reflexivity. }
  assert (u:forall x,x<m -> Take s i x=Take a i x).
  { intros x hx. unfold Take. rewrite eq by assumption. reflexivity. }
  unfold Branch,AllowedNext,Drops,Required.
  rewrite (lock_same t k m d _ _ i live),(ih _ _ u),(eq i hi). reflexivity.
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros t k m d f q.
  set (g:=AllowedNext t k m d f).
  set (F:=Full t k m d f).
  induction q as [|q ih];intros s i len hi req;unfold eqN,successor in len;unfold ltN in hi.
  - pose proof (proj1 (proj1 (Bool.andb_true_iff _ _) req)) as on.
    change (s i=true) in on. pose proof (take_size _ _ _ hi on) as small.
    assert (allowed:g s i=true) by (unfold g,AllowedNext,orB;rewrite req;apply Bool.orb_true_r).
    assert (e:forall j,j<m -> Branch g (F 0) s j=(if j=?i then 1 else 0)).
    { intros j hj. unfold Branch,choose. destruct (Nat.eqb_spec j i) as [->|ne].
      - rewrite allowed. reflexivity.
      - destruct (g s j) eqn:u;[|reflexivity].
        assert (h:Take s i j=true).
        { rewrite skipped by lia. exact (allowed_pending _ _ _ _ _ _ _ u). }
        pose proof (take_size _ _ _ hj h). lia. }
    change (sumTo m (Branch g (F 0) s)=1).
    rewrite (sum_eq _ _ _ e),unit_sum,(proj2 (Nat.ltb_lt _ _) hi). reflexivity.
  - pose proof (proj1 (proj1 (Bool.andb_true_iff _ _) (proj2 (proj1 (Bool.andb_true_iff _ _) req)))) as stay.
    change (f i=true) in stay.
    set (value:=F (S q) (Take s i)). set (rest:=Branch g (F q) (Take s i)).
    assert (e:forall j,j<m -> Branch g (F (S q)) s j=
        (if j=?i then value else 0)+S q * rest j).
    { intros j hj. destruct (Nat.eq_dec j i) as [->|ne].
      - assert (u:g s i=true) by (unfold g,AllowedNext,orB;rewrite req;apply Bool.orb_true_r).
        assert (no:g (Take s i) i=false).
        { unfold g,AllowedNext,Drops,Required. rewrite taken. reflexivity. }
        unfold rest,Branch,choose,zero,value. rewrite u,no,Nat.eqb_refl. lia.
      - assert (z:g (Take s i) j=g s j) by (apply ignore;[exact stay|lia]).
        unfold rest,Branch,choose. rewrite z,(proj2 (Nat.eqb_neq _ _) ne).
        destruct (g s j) eqn:ok;[|unfold zero;lia].
        pose proof (take_size _ _ _ hj (allowed_pending _ _ _ _ _ _ _ ok)) as small.
        pose proof (ih (Take s j) i ltac:(unfold eqN,successor;lia) hi
          (persist t k m d f s i j ltac:(unfold neN;lia) req)) as move.
        change (F (S q) (Take s j)=S q * F q (Take (Take s j) i)) in move.
        assert (comm:F q (Take (Take s j) i)=F q (Take (Take s i) j)).
        { apply full_same. intros x hx. unfold Take,andB.
          destruct (s x),(notB (sameN j x)),(notB (sameN i x));reflexivity. }
        rewrite move,comm. reflexivity. }
    change (sumTo m (Branch g (F (S q)) s)=S (S q)*value).
    rewrite (sum_eq _ _ _ e),(sum_pair m (fun j => if j=?i then value else 0) (fun j => S q*rest j)),
      unit_sum,sum_scale,(proj2 (Nat.ltb_lt _ _) hi).
    change (value+S q*value=S (S q)*value). lia.
Qed.

Lemma lock_on m t k f s d i (cover:Covers t k m d f) (incl:Contains m f s)
    (hi:i<m) (yes:Lock t k m d s i=true) : f i=true.
Proof.
  destruct (proj1 (lock_law _ _ _ _ _ _) yes) as [a [l [u only]]].
  destruct (cover a l (ex_intro _ i (conj hi u))) as [x [hx [keep matchX]]].
  destruct (Nat.eq_dec i x) as [->|e];[exact keep|].
  pose proof (only x hx e matchX) as no. pose proof (incl x hx keep) as on.
  unfold eqB,lit,off in no,on. congruence.
Qed.

Lemma lock_live m t k f s d i (incl:Contains m f s) :
    Lock t k m d (Live f s) i=Lock t k m d s i.
Proof.
  apply lock_same. intros j hj. unfold Live,orB.
  destruct (f j) eqn:y;[exact (eq_sym (incl j hj y))|reflexivity].
Qed.

Theorem split_law : SplitLaw.
Proof.
  intros t k m d f s cover incl.
  enough (forall n,n<=m -> size n s=size n (Free t k m d s) + size n (Required t k m d f s))
    as key by exact (key m (Nat.le_refl m)).
  intro n. induction n as [|n ih];intro l;[reflexivity|].
  assert (eq:Required t k m d f s n=(s n && Lock t k m d s n)).
  { unfold Required. rewrite (lock_live _ _ _ _ _ _ _ incl).
    destruct (Lock t k m d s n) eqn:u.
    - rewrite (lock_on _ _ _ _ _ _ _ cover incl l u). reflexivity.
    - unfold andB. destruct (f n);reflexivity. }
  cbn [size]. rewrite eq,(ih ltac:(lia)).
  unfold Free,andB,notB in *. destruct (s n),(Lock t k m d s n);cbn [andb negb];lia.
Qed.

Theorem recurrence_law : RecurrenceLaw.
Proof.
  intros t k m d f q s cover incl len.
  set (G:=Full t k m d f (S q) s).
  set (child:=Full t k m d f q).
  set (must:=Required t k m d f s).
  set (dcost:=Branch (Drops f) child s).
  set (costs:=Branch (AllowedNext t k m d f) child s).
  assert (part:forall i,i<m -> S q*costs i=S q*dcost i+(if must i then G else 0)).
  { intros i hi. destruct (must i) eqn:req.
    - assert (on:f i=true).
      { unfold must,Required,andB in req. repeat rewrite Bool.andb_true_iff in req. tauto. }
      assert (y:AllowedNext t k m d f s i=true).
      { unfold AllowedNext,orB. unfold must in req. rewrite req. apply Bool.orb_true_r. }
      assert (z:Drops f s i=false).
      { unfold Drops,andB. rewrite on. destruct (s i);reflexivity. }
      assert (value:G=S q*child (Take s i)) by exact (forced_law _ _ _ _ _ _ _ _ len hi req).
      unfold costs,dcost,Branch,choose,zero. rewrite y,z,value. lia.
    - unfold costs,dcost,Branch,AllowedNext,orB. unfold must in req.
      rewrite req,Bool.orb_false_r. lia. }
  pose proof (sum_eq m _ _ part) as price.
  rewrite sum_scale,(sum_pair m (fun i => S q*dcost i) (fun i => if must i then G else 0)),
    sum_scale,as_sum in price.
  change (S q*G=S q*sumTo m dcost+size m must*G) in price.
  assert (count:S q=Denom t k m d s+size m must)
    by exact (eq_trans (eq_sym len) (split_law _ _ _ _ _ _ cover incl)).
  change (Denom t k m d s * G=S q*sumTo m dcost). nia.
Qed.

Lemma pick m s (non:0<size m s) : exists i,i<m /\ s i=true.
Proof.
  induction m as [|m ih];cbn [size] in non;[lia|].
  destruct (s m) eqn:e.
  - exists m. split;[lia|exact e].
  - destruct (ih ltac:(lia)) as [i [hi u]]. exists i. split;[lia|exact u].
Qed.

Lemma all_forced t k m d f q s (count:size m s=q)
    (forced:forall i,i<m -> s i=true -> Required t k m d f s i=true) :
    Full t k m d f q s=Factorial q.
Proof.
  revert s count forced. induction q as [|q ih];intros s count forced;[reflexivity|].
  destruct (pick m s ltac:(lia)) as [i [hi yes]].
  assert (tail:size m (Take s i)=q) by (pose proof (take_size m i s hi yes);lia).
  assert (all:forall j,j<m -> Take s i j=true -> Required t k m d f (Take s i) j=true).
  { intros j hj on. destruct (Nat.eq_dec i j) as [->|e];[rewrite taken in on;discriminate|].
    rewrite skipped in on by assumption.
    exact (persist t k m d f s j i ltac:(lia) (forced j hj on)). }
  pose proof (forced_law t k m d f q s i count hi (forced i hi yes)) as h.
  unfold eqN,times,successor in h.
  rewrite h,(ih _ tail all),Nat.mul_comm. reflexivity.
Qed.

Theorem stop_law : StopLaw.
Proof.
  intros t k m d f s cover incl done.
  apply all_forced;[reflexivity|]. intros i hi y.
  assert (locked:Lock t k m d s i=true).
  { destruct (Lock t k m d s i) eqn:a;[reflexivity|].
    assert (z:Free t k m d s i=true) by (unfold Free;rewrite y,a;reflexivity).
    pose proof (take_size m i _ hi z).
    unfold eqN,Denom,zero in done. lia. }
  unfold Required. rewrite (lock_live m t k f s d i incl),y,locked,
    (lock_on _ _ _ _ _ _ _ cover incl hi locked). reflexivity.
Qed.

Theorem jump_law : JumpLaw.
Proof.
  intros t k m d f q.
  induction q as [|q ih];intros s cover incl l;[reflexivity|]. unfold eqN in l.
  set (next:=Branch (Drops f) (Jump t k m d f q) s).
  set (prev:=Branch (Drops f) (Full t k m d f q) s).
  assert (e:sumTo m next=sumTo m prev).
  { apply sum_eq. intros i hi. unfold next,prev,Branch,choose.
    destruct (Drops f s i) eqn:v;[|reflexivity].
    unfold Drops,andB,notB in v. rewrite Bool.andb_true_iff,Bool.negb_true_iff in v.
    destruct v as [kept no].
    assert (inc:Contains m f (Take s i)).
    { intros j hj on. unfold eqB,lit in on. assert (ne:i<>j) by (intro;subst;congruence).
      rewrite (skipped i j s ne). exact (incl j hj on). }
    pose proof (take_size m i s hi kept).
    exact (ih _ cover inc ltac:(unfold eqN;lia)). }
  set (den:=Denom t k m d s).
  change ((if den=?0 then Factorial (S q) else (S q*sumTo m next)/den)=Full t k m d f (S q) s).
  destruct (Nat.eqb_spec den 0) as [empty|ne].
  - rewrite <- l. exact (eq_sym (stop_law t k m d f s cover incl empty)).
  - pose proof (recurrence_law _ _ _ _ _ q s cover incl l) as cost.
    change (den*Full t k m d f (S q) s=S q*sumTo m prev) in cost.
    rewrite e,<- cost,Nat.mul_comm. apply Nat.div_mul. exact ne.
Qed.

Lemma fresh_size m : size m Fresh=m.
Proof. induction m;[reflexivity|]. cbn [size]. rewrite IHm. change (m+1=S m). lia. Qed.

Theorem total_law : TotalLaw.
Proof.
  intros t k m d f cover.
  exact (jump_law _ _ _ _ _ m Fresh cover ltac:(intros i l u;reflexivity) (fresh_size m)).
Qed.

Theorem index_law : IndexLaw.
Proof.
  intros t k m d f cover. rewrite (total_law _ _ _ _ _ cover). split.
  - intros w accepted. exact (range_law _ _ _ _ _ (proj2 (walk_law _ _ _ _ _ _ cover) accepted)).
  - intros z l. destruct (label_law _ _ _ _ _ l) as [w [valid num]].
    exists w. split;[exact (proj1 (walk_law _ _ _ _ _ _ cover) valid)|].
    split;[exact num|]. intros v plays same.
    exact (disjoint_law _ _ _ _ _ _ valid (proj2 (walk_law _ _ _ _ _ _ cover) plays)
      (eq_trans num (eq_sym same))).
Qed.

Theorem positive_law : PositiveLaw.
Proof.
  intros t k m d f cover. destruct (index_law t k m d f cover) as [bound labels]. split.
  - intro l. destruct (labels 0 l) as [w [[r [ord ok]] _]].
    apply (proj2 (reach_law _ _ _ _ _)). exists r. exact (conj (proj1 ord) ok).
  - intro valid. destruct (proj1 (reach_law _ _ _ _ _) valid) as [r [ord ok]].
    destruct (invert m r ord) as [w [c _]].
    exact (Nat.le_lt_trans _ _ _ (Nat.le_0_l _) (bound w (ex_intro _ r (conj c ok)))).
Qed.

Theorem uncovered_law : UncoveredLaw.
Proof.
  intros t k m d f no w [r [clock yes]].
  exact (no (proj1 (proj1 (receipt_law _ _ _ _ _ _ (proj1 clock)) yes))).
Qed.

Theorem guard_law : GuardLaw.
Proof.
  split;[|reflexivity]. intro cover.
  assert (hit:HitList zero one Generalist (fun _ => false)).
  { exists 0. split;[apply Nat.lt_0_succ|]. intros x hx u. reflexivity. }
  destruct (cover _ (Nat.le_refl 0) hit) as [i [_ [y _]]]. discriminate.
Qed.
Theorem same_label_law : SameLabelLaw.
Proof.
  intros m g q. induction q as [|q ih];intros s w v e;[reflexivity|].
  pose proof (e 0 (Nat.lt_0_succ _)) as x.
  assert (tail:Agree q (Tail w) (Tail v)).
  { intros i hi. exact (e (S i) (proj1 (Nat.succ_lt_mono _ _) hi)). }
  unfold eqN in x|-*. rewrite !number_step,x,(ih _ _ _ tail). reflexivity.
Qed.

Theorem check_law : CheckLaw.
Proof.
  intros t k m d f. unfold Checked,eqB,notB,lit. rewrite Bool.negb_true_iff,not_exists.
  split.
  - intros ok a l [i [hi pass]]. destruct (f i) eqn:on.
    + exists i. exact (conj hi (conj on pass)).
    + specialize (ok i hi). rewrite on in ok. change (Lock t k m d f i=false) in ok.
      destruct (replacement_law _ _ _ _ _ _ _ ok l pass) as [j [hj [_ [yes u]]]].
      exists j. exact (conj hj (conj yes u)).
  - intros cover i hi. unfold andB. destruct (Lock t k m d f i) eqn:y.
    + rewrite (lock_on _ _ _ _ _ _ _ cover ltac:(intros x l u;exact u) hi y). reflexivity.
    + destruct (f i);reflexivity.
Qed.

Theorem answer_law : AnswerLaw.
Proof.
  intros t k m d f. unfold Answer,choose. destruct (Checked t k m d f) eqn:h.
  - exact (index_law t k m d f (proj1 (check_law t k m d f) h)).
  - assert (miss:~Covers t k m d f).
    { intro y. pose proof (proj2 (check_law _ _ _ _ _) y) as u. unfold eqB,lit in u. congruence. }
    split.
    + intros w e. exfalso. exact (uncovered_law _ _ _ _ _ miss w e).
    + intros i l. unfold ltN,zero in l. lia.
Qed.

Theorem exists_law : ExistsLaw.
Proof.
  intros t k m d f. split.
  - intro l. destruct (proj2 (answer_law t k m d f) 0 l) as [w [[r [c y]] _]].
    apply (proj2 (reach_law _ _ _ _ _)). exists r. exact (conj (proj1 c) y).
  - intro final. pose proof (proj2 (check_law t k m d f) (proj1 final)) as yes.
    unfold Answer,choose. rewrite yes.
    exact (proj2 (positive_law t k m d f (proj1 final)) final).
Qed.
