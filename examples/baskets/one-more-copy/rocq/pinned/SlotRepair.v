From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime.
Definition below (i n:nat) := Nat.ltb i n.
Definition larger (a b:nat) := Nat.max a b.

Definition AllSlots : Mark :=
fun _ => lit
.

Definition NoLock : Mark :=
fun _ => off
.

Definition Good : View -> Mark :=
fun w i => notB (sameN (w i) zero)
.

Definition Wrong : View -> Mark :=
fun w i => sameN (w i) zero
.

Definition Changed : View -> View -> Mark :=
fun w v i => notB (sameN (w i) (v i))
.

Definition Skip : nat -> View -> Mark -> Mark :=
fun n w l x => notB (anyIndex n (fun i => andB (l i) (sameN (w i) (successor x))))
.

Definition Gaps : nat -> nat -> View -> Mark -> nat :=
fun k n w l => size k (Skip n w l)
.

Definition Missing : nat -> nat -> View -> nat :=
fun k n w => Gaps k n w AllSlots
.

Definition Bad : nat -> View -> nat :=
fun n w => size n (Wrong w)
.

Definition Free : nat -> Mark -> nat :=
fun n l => minus n (size n l)
.

Definition Safe : nat -> View -> Mark -> Prop :=
fun n w l => EveryQuote.Sub n l (Good w)
.

Definition Fixed : nat -> View -> Mark -> View -> Prop :=
fun n w l v => allN (fun i => implies (ltN i n)
   (implies (eqB (l i) lit) (eqN (w i) (v i))))
.

Definition Done : nat -> nat -> View -> Prop :=
fun k n v => both (Safe n v AllSlots) (allN (fun x => implies (ltN x k)
    (someN (fun i => both (ltN i n) (eqN (v i) (successor x))))))
.

Definition Extension : nat -> nat -> View -> Mark -> nat -> View -> Prop :=
fun k n w l a v => both (Fixed n w l v) (Done k (addN n a) v)
.

Definition Allows : nat -> nat -> View -> Mark -> nat -> nat -> Prop :=
fun k n w l p a => someN (fun q => both (leN q a) (someMap (fun v =>
   both (Extension k n w l q v) (leN (size n (Changed w v)) p))))
.

Definition Checks : nat -> nat -> View -> Mark -> nat -> nat -> Prop :=
fun k n w l p a => both (Safe n w l)
   (both (leN (Gaps k n w l) (addN (Free n l) a))
    (both (leN (Bad n w) p) (leN (Missing k n w) (addN p a))))
.

Definition MinAdd : nat -> nat -> View -> Mark -> nat :=
fun k n w l => minus (Gaps k n w l) (Free n l)
.

Definition MinTouch : nat -> nat -> View -> nat :=
fun k n w => larger (Bad n w) (Missing k n w)
.

Definition MinOld : nat -> nat -> View -> nat -> nat :=
fun k n w a => larger (Bad n w) (minus (Missing k n w) a)
.

Definition WholePrice : nat -> nat -> View -> Mark -> nat -> Prop :=
fun k n w l c => someN (fun p => someN (fun a =>
   both (leN (addN p a) c) (Allows k n w l p a)))
.

Definition Supply : nat -> Mark -> nat -> Mark -> View -> Prop :=
fun k s n t v => allN (fun x => implies (ltN x k) (implies (eqB (s x) lit)
   (someN (fun i => both (ltN i n) (both (eqB (t i) lit) (eqN (v i) (successor x)))))))
.

Definition Anchor : nat -> nat -> View -> Mark -> Mark -> Prop :=
fun k n w l t => both (EveryQuote.Sub n l t) (both (Safe n w t)
   (both (eqN (Gaps k n w t) (Missing k n w))
     (leN (addN (size n t) (Missing k n w)) (addN (size n l) (Gaps k n w l)))))
.

Definition Best : nat -> nat -> View -> Mark -> nat -> nat -> Prop :=
fun k n w l p a => both (Allows k n w l p a) (allN (fun i => allN (fun j =>
   implies (leN i p) (implies (leN j a) (implies (Allows k n w l i j)
    (both (eqN p i) (eqN a j)))))))
.

Definition Trio : View :=
fun i => choose (sameN i two) zero one
.

Definition BothCopies : Mark :=
fun i => below i two
.

Definition Blocked : nat -> View -> Mark -> bool :=
fun n w l => anyIndex n (fun i => andB (l i) (Wrong w i))
.

Definition Score : nat -> nat -> View -> Mark -> nat -> nat -> nat :=
fun k n w l p a => addN (choose (Blocked n w l) one zero)
    (addN (choose (below (addN (Free n l) a) (Gaps k n w l)) two zero)
      (addN (choose (below p (Bad n w)) four zero)
        (choose (below (addN p a) (Missing k n w)) (power three) zero)))
.

Definition FourRows : View :=
fun i => choose (below i two) one (choose (sameN i two) two zero)
.

Definition LastOnly : Mark :=
fun i => sameN i three
.

Definition Pack : bool -> bool -> bool -> bool -> nat :=
fun h i j y => addN (choose h one zero) (addN (choose i two zero)
   (addN (choose j four zero) (choose y (power three) zero)))
.

Definition MissingLaw : Prop :=
allN (fun n => allMap (fun w => eachMark (fun l => allN (fun x =>
  iffP (eqB (Skip n w l x) off)
    (someN (fun i => both (ltN i n) (both (eqB (l i) lit) (eqN (w i) (successor x)))))))))
.

Definition SupplyLaw : Prop :=
allN (fun k => eachMark (fun s => allN (fun n => eachMark (fun t =>
  iffP (someMap (fun v => Supply k s n t v)) (leN (size k s) (size n t))))))
.

Definition GuardLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun a =>
  iffP (someMap (fun v => Extension k n w l a v))
   (both (Safe n w l) (leN (Gaps k n w l) (addN (Free n l) a))))))))
.

Definition PreserveLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  implies (Safe n w l) (someRead (fun t => Anchor k n w l t))))))
.

Definition RoomLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  implies (Safe n w l)
    (leN (addN (Gaps k n w l) (Bad n w)) (addN (Free n l) (Missing k n w)))))))
.

Definition NecessaryLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  implies (Allows k n w l p a) (Checks k n w l p a)))))))
.

Definition SufficientLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  implies (Checks k n w l p a)
    (someMap (fun v => both (Extension k n w l a v) (leN (size n (Changed w v)) p)))))))))
.

Definition BudgetLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a) (Checks k n w l p a)))))))
.

Definition FrontierLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a) (both (Safe n w l)
    (both (leN (Bad n w) p) (both (leN (MinAdd k n w l) a)
       (leN (MinTouch k n w) (addN p a)))))))))))
.

Definition VetoLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  iffP (someN (fun p => someN (fun a => Allows k n w l p a))) (Safe n w l)))))
.

Definition OldLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a)
    (both (Safe n w l) (both (leN (MinAdd k n w l) a) (leN (MinOld k n w a) p)))))))))
.

Definition NewLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Allows k n w l p a) (both (Safe n w l) (both (leN (Bad n w) p)
    (leN (larger (MinAdd k n w l) (minus (Missing k n w) p)) a)))))))))
.

Definition TotalLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun c =>
  iffP (WholePrice k n w l c) (both (Safe n w l) (leN (MinTouch k n w) c)))))))
.

Definition SegmentLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (Best k n w l p a) (both (Safe n w l)
   (both (leN (Bad n w) p) (both (leN (MinAdd k n w l) a)
    (eqN (addN p a) (MinTouch k n w)))))))))))
.

Definition SameCostLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun c =>
  implies (Safe n w l)
    (iffP (WholePrice k n w l c) (WholePrice k n w NoLock c)))))))
.

Definition AppendLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun a =>
  iffP (Allows k n w l zero a) (both (eqN (Bad n w) zero) (leN (Missing k n w) a)))))))
.

Definition ExampleLaw : Prop :=
both (Allows three three Trio NoLock two zero)
   (both (deny (Allows three three Trio BothCopies two zero))
    (both (Allows three three Trio BothCopies one one)
       (allN (fun p => allN (fun a => deny (Allows three three Trio AllSlots p a))))))
.

Definition BlockLaw : Prop :=
allN (fun n => allMap (fun w => eachMark (fun l =>
  iffP (eqB (Blocked n w l) off) (Safe n w l))))
.

Definition ScoreLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  iffP (eqN (Score k n w l p a) zero) (Allows k n w l p a)))))))
.

Definition IndependenceLaw : Prop :=
both (eqN (Score four four FourRows LastOnly one one) one)
   (both (eqN (Score four four FourRows BothCopies two zero) two)
    (both (eqN (Score four four FourRows NoLock zero two) four)
      (eqN (Score four four FourRows NoLock one zero) (power three))))
.

Definition ChoicesLaw : Prop :=
both (Best four four FourRows NoLock two zero)
   (both (Best four four FourRows NoLock one one)
    (both (Best four four FourRows BothCopies one one)
      (deny (Allows four four FourRows BothCopies two zero))))
.

Definition DecodeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a => allB (fun h => allB (fun d => allB (fun f => allB (fun g =>
  iffP (eqN (Score k n w l p a) (Pack h d f g))
   (both (eqB (Blocked n w l) h)
     (both (eqB (below (addN (Free n l) a) (Gaps k n w l)) d)
       (both (eqB (below p (Bad n w)) f) (eqB (below (addN p a) (Missing k n w)) g))))))))))))))
.

Definition RangeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  ltN (Score k n w l p a) (power four)))))))
.

Definition AbsentLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun p => allN (fun a =>
  neN (Score k n w l p a) six))))))
.

Theorem missing_law : MissingLaw.
Proof.
  intros n w l x. unfold Skip,notB,andB,sameN,eqB,eqN,lit,off,someN,both,ltN,iffP.
  rewrite Bool.negb_false_iff,DecisionTime.any_ok. split.
  - intros [i [a b]]. rewrite Bool.andb_true_iff,Nat.eqb_eq in b. exists i. auto.
  - intros [i [a b]]. exists i. rewrite Bool.andb_true_iff,Nat.eqb_eq. auto.
Qed.

Lemma mono i n s (h:i<=n) : size i s<=size n s.
Proof.
  induction n as [|n ih];[assert (i=0) by lia;subst i;lia|].
  destruct (Nat.eq_dec i (S n)) as [e|e];[subst;lia|].
  specialize (ih ltac:(lia)). cbn [size]. lia.
Qed.

Lemma rank_lt i n s (l:i<n) (yes:s i=true) : size i s<size n s.
Proof.
  pose proof (mono (S i) n s l) as v. cbn [size] in v. rewrite yes in v. lia.
Qed.

Lemma rank_unique s i j (a:s i=true) (b:s j=true) (e:size i s=size j s) : i=j.
Proof.
  destruct (lt_dec i j) as [h|h];[pose proof (rank_lt i j s h a);lia|].
  destruct (lt_dec j i) as [g|g];[pose proof (rank_lt j i s g b);lia|lia].
Qed.

Lemma read_rank n s z (l:z<size n s) : exists i,i<n /\ s i=true /\ size i s=z.
Proof.
  induction n as [|n ih];[cbn in l;lia|].
  cbn [size] in l. destruct (lt_dec z (size n s)) as [e|e].
  - destruct (ih e) as [i [g [a b]]]. exists i. split;[lia|auto].
  - destruct (s n) eqn:h;[exists n;repeat split;auto;lia|lia].
Qed.

Lemma decode n s : exists f:View,forall z,z<size n s -> f z<n /\ s (f z)=true /\ size (f z) s=z.
Proof.
  exact (LineItems.finite_choices _ (fun z i => i<n /\ s i=true /\ size i s=z) (read_rank n s)).
Qed.

Theorem supply_law : SupplyLaw.
Proof.
  intros k s n t. split.
  - intros [v h]. destruct (decode k s) as [f good].
    assert (hit:forall z,z<size k s -> exists i,i<n /\ t i=true /\ v i=S (f z)).
    { intros z l. exact (h _ (proj1 (good z l)) (proj1 (proj2 (good z l)))). }
    destruct (LineItems.finite_choices _ _ hit) as [w loc].
    apply (proj1 (RunNames.capacity_law _ _)). exists (fun z => size (w z) t). split.
    + intros z l. apply rank_lt;[exact (proj1 (loc z l))|exact (proj1 (proj2 (loc z l)))].
    + apply label_law. intros x y a b e.
      pose proof (rank_unique t _ _ (proj1 (proj2 (loc x a))) (proj1 (proj2 (loc y b))) e) as equal.
      pose proof (proj2 (proj2 (loc x a))) as p. rewrite equal,(proj2 (proj2 (loc y b))) in p.
      assert (val:f y=f x) by lia. pose proof (proj2 (proj2 (good y b))) as g.
      rewrite val,(proj2 (proj2 (good x a))) in g. exact g.
  - intro total. destruct (decode k s) as [f good]. destruct (decode n t) as [w loc].
    exists (fun i => S (f (size i t))). intros x l yes.
    pose proof (rank_lt x k s l yes) as g.
    destruct (loc _ (Nat.lt_le_trans _ _ _ g total)) as [a [b c]].
    exists (w (size x s)). split;[exact a|]. split;[exact b|].
    change (S (f (size (w (size x s)) t))=S x). rewrite c.
    f_equal. apply (rank_unique s);[exact (proj1 (proj2 (good _ g)))|exact yes|exact (proj2 (proj2 (good _ g)))].
Qed.

Definition unlocked n (l:Mark) i := negb ((i <? n) && l i).

Lemma room n l a : size (n+a) (unlocked n l)=Free n l+a.
Proof.
  assert (counts:forall j,j<=n -> size j (unlocked n l)+size j l=j).
  { intro j. induction j as [|j ih];[reflexivity|]. intro e. specialize (ih ltac:(lia)).
    assert (z:unlocked n l j=negb (l j)).
    { unfold unlocked. rewrite (proj2 (Nat.ltb_lt j n) e). reflexivity. }
    cbn [size]. rewrite z. destruct (l j);cbn;lia. }
  induction a as [|a ih].
  - pose proof (counts n (Nat.le_refl _)). unfold Free,minus. rewrite !Nat.add_0_r. lia.
  - rewrite Nat.add_succ_r. cbn [size]. rewrite ih.
    assert (z:unlocked n l (n+a)=true).
    { unfold unlocked. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r n a)). reflexivity. }
    rewrite z. lia.
Qed.

Lemma good_iff v i : Good v i=true <-> v i<>0.
Proof. unfold Good,notB,sameN,zero. rewrite Bool.negb_true_iff,Nat.eqb_neq. reflexivity. Qed.

Lemma outside n l i : unlocked n l i=false <-> i<n /\ l i=true.
Proof.
  unfold unlocked. rewrite Bool.negb_false_iff,Bool.andb_true_iff,Nat.ltb_lt. reflexivity.
Qed.

Theorem guard_law : GuardLaw.
Proof.
  intros k n w l a.
  assert (capacity:(exists v,Supply k (Skip n w l) (n+a) (unlocked n l) v) <->
      Gaps k n w l<=Free n l+a).
  { rewrite <-room. exact (supply_law _ _ _ _). }
  split.
  - intros [v [fix1 [valid seen]]]. split.
    + intros i g on. apply good_iff. rewrite (fix1 i g on). apply good_iff.
      apply valid;[unfold ltN,addN in *;lia|reflexivity].
    + apply capacity. exists v. intros x g missing. destruct (seen x g) as [i [t yes]].
      exists i. split;[exact t|]. split;[|exact yes].
      change (unlocked n l i=true). destruct (unlocked n l i) eqn:e;[reflexivity|].
      apply outside in e. destruct e as [r z]. exfalso.
      assert (b:Skip n w l x=false).
      { apply missing_law. exists i. split;[assumption|]. split;[exact z|exact (eq_trans (fix1 i r z) yes)]. }
      exact (Bool.diff_false_true (eq_trans (eq_sym b) missing)).
  - intros [safe h]. destruct (proj2 capacity h) as [supply ok].
    pose (v:=fun i => if unlocked n l i then (if Nat.eq_dec (supply i) 0 then S k else supply i) else w i).
    assert (fixed:Fixed n w l v).
    { intros i g y. unfold eqN,v. rewrite (proj2 (outside n l i) (conj g y)). reflexivity. }
    exists v. split;[exact fixed|]. split.
    + intros i bound any. apply good_iff. unfold v. destruct (unlocked n l i) eqn:b.
      * destruct (Nat.eq_dec (supply i) 0);lia.
      * apply outside in b. destruct b as [r z]. apply good_iff. exact (safe _ r z).
    + intros x g. destruct (Skip n w l x) eqn:b.
      * destruct (ok x g b) as [i [e [z yes]]]. exists i. split;[assumption|].
        unfold v,eqN. rewrite z,yes. cbn. reflexivity.
      * destruct (proj1 (missing_law _ _ _ _) b) as [i [e [z yes]]].
        exists i. split;[unfold ltN,addN in *;lia|]. exact (eq_trans (eq_sym (fixed _ e z)) yes).
Qed.

Lemma subset_size n s t (g:EveryQuote.Sub n s t) : size n s<=size n t.
Proof.
  induction n as [|n ih];[reflexivity|].
  assert (rest:size n s<=size n t).
  { apply ih. intros i l. apply g. unfold ltN in *;lia. }
  specialize (g n (Nat.lt_succ_diag_r _)). unfold implies,eqB,lit in g.
  cbn [size]. destruct (s n),(t n);try lia;congruence.
Qed.

Lemma bounded n s : size n s<=n.
Proof. induction n as [|n ih];[reflexivity|]. cbn [size]. destruct (s n);lia. Qed.

Lemma sizes n (p q:Mark) (eq:forall i,i<n -> p i=q i) : size n p=size n q.
Proof.
  apply Nat.le_antisymm;apply subset_size;intros i l v;[rewrite <-(eq i l)|rewrite (eq i l)];exact v.
Qed.

Lemma skip_mono n w s t (g:EveryQuote.Sub n s t) x
    (no:Skip n w t x=true) : Skip n w s x=true.
Proof.
  destruct (Skip n w s x) eqn:h;[reflexivity|].
  destruct (proj1 (missing_law _ _ _ _) h) as [i [e [b c]]].
  assert (z:Skip n w t x=false) by (apply missing_law;exists i;split;[exact e|split;[apply g|];assumption]).
  congruence.
Qed.

Lemma rem_size k n w s t (g:EveryQuote.Sub n s t) : Gaps k n w t<=Gaps k n w s.
Proof. apply subset_size. intros x l e. exact (skip_mono n w s t g x e). Qed.

Definition includeAt (s:Mark) i j := s j || Nat.eqb j i.

Lemma size_add n s i : size n (includeAt s i)<=size n s+1.
Proof.
  induction n as [|n ih];[cbn;lia|].
  destruct (Nat.eq_dec i n) as [e|e].
  - assert (same:size n (includeAt s i)=size n s).
    { apply sizes. intros j l. unfold includeAt. rewrite (proj2 (Nat.eqb_neq j i) ltac:(lia)),Bool.orb_false_r. reflexivity. }
    cbn [size]. rewrite same. destruct (includeAt s i n),(s n);lia.
  - assert (same:includeAt s i n=s n).
    { unfold includeAt. rewrite (proj2 (Nat.eqb_neq n i) ltac:(lia)),Bool.orb_false_r. reflexivity. }
    cbn [size]. rewrite same. lia.
Qed.

Lemma sandwich k n w s t (sub:EveryQuote.Sub n s t)
    (all:Gaps k n w s=Missing k n w) : Gaps k n w t=Missing k n w.
Proof.
  apply Nat.le_antisymm.
  - rewrite <-all. apply rem_size. assumption.
  - apply rem_size. intros i l v. reflexivity.
Qed.

Theorem preserve_law : PreserveLaw.
Proof.
  intros k n w l valid. induction k as [|k ih].
  - exists l. split;[intros i h v;exact v|]. split;[exact valid|]. split;[reflexivity|apply Nat.le_refl].
  - destruct ih as [t [sub [safe [same price]]]]. unfold leN,addN in price.
    assert (step:forall s,Gaps (S k) n w s=Gaps k n w s+(if Skip n w s k then 1 else 0))
      by (intro;reflexivity).
    assert (real:Missing (S k) n w=Missing k n w+(if Skip n w AllSlots k then 1 else 0))
      by reflexivity.
    assert (whole:forall s:Mark, EveryQuote.Sub n s AllSlots) by (intros s i g y;reflexivity).
    destruct (Bool.bool_dec (Skip n w t k) (Skip n w AllSlots k)) as [h|h].
    + exists t. split;[assumption|]. split;[assumption|]. split.
      * unfold eqN. rewrite step,real,same,h. reflexivity.
      * unfold leN,addN. rewrite real,step. destruct (Skip n w AllSlots k) eqn:e.
        -- rewrite (skip_mono _ _ _ _ (whole l) _ e). lia.
        -- destruct (Skip n w l k);lia.
    + assert (seen:Skip n w AllSlots k=false).
      { destruct (Skip n w AllSlots k) eqn:b;[|reflexivity].
        exfalso. apply h. exact (skip_mono _ _ _ _ (whole t) _ b). }
      assert (miss:Skip n w t k=true) by (destruct (Skip n w t k);congruence).
      pose proof (skip_mono _ _ _ _ sub k miss) as need.
      destruct (proj1 (missing_law _ _ _ _) seen) as [i [e [_ yes]]].
      assert (more:EveryQuote.Sub n t (includeAt t i)).
      { intros v g b. apply Bool.orb_true_iff. left. exact b. }
      assert (on:includeAt t i i=true) by (unfold includeAt;rewrite Nat.eqb_refl,Bool.orb_true_r;reflexivity).
      assert (filled:Skip n w (includeAt t i) k=false).
      { apply missing_law. exists i. split;[exact e|]. split;assumption. }
      exists (includeAt t i). split;[intros x g y;exact (more x g (sub x g y))|]. split.
      * intros x g y. destruct (proj1 (Bool.orb_true_iff _ _) y) as [z|z].
        -- exact (safe x g z).
        -- apply Nat.eqb_eq in z. subst x. apply good_iff. change (w i=S k) in yes. lia.
      * split.
        -- unfold eqN. rewrite step,real,(sandwich _ _ _ _ _ more same),filled,seen. reflexivity.
        -- pose proof (size_add n t i). unfold leN,addN. rewrite real,step,seen,need. lia.
Qed.

Lemma diff n s t (g:EveryQuote.Sub n t s) :
    size n (fun i => s i && negb (t i)) + size n t = size n s.
Proof.
  induction n as [|n ih];[reflexivity|].
  specialize (ih (fun i l => g i (Nat.lt_lt_succ_r _ _ l))).
  specialize (g n (Nat.lt_succ_diag_r _)). unfold implies,eqB,lit in g.
  cbn [size]. destruct (s n),(t n);cbn;try lia;congruence.
Qed.

Lemma good_total n w : size n (Good w)+Bad n w=n.
Proof.
  unfold Bad. induction n as [|n ih];[reflexivity|].
  assert (h:Good w n=negb (Wrong w n)) by reflexivity.
  cbn [size]. rewrite h. destruct (Wrong w n);cbn;lia.
Qed.

Theorem room_law : RoomLaw.
Proof.
  intros k n w l valid.
  pose (old:=Skip n w l). pose (absent:=Skip n w AllSlots). pose (good:=Good w).
  assert (cover:Supply k (fun x => old x && negb (absent x)) n (fun i => good i && negb (l i)) w).
  { intros x g h. destruct (proj1 (Bool.andb_true_iff _ _) h) as [a b].
    apply Bool.negb_true_iff in b. destruct (proj1 (missing_law _ _ _ _) b) as [i [v [_ y]]].
    assert (z:l i=false).
    { destruct (l i) eqn:e;[|reflexivity].
      assert (no:Skip n w l x=false).
      { apply missing_law. exists i. split;[exact v|]. split;assumption. }
      exact (False_rect _ (Bool.diff_false_true (eq_trans (eq_sym no) a))). }
    assert (t:good i=true) by (apply good_iff;change (w i=S x) in y;lia).
    exists i. split;[exact v|]. split;[rewrite z,t;reflexivity|exact y]. }
  assert (f:size k (fun x => old x && negb (absent x))<=size n (fun i => good i && negb (l i))).
  { apply (proj1 (supply_law _ _ _ _)). exists w. exact cover. }
  assert (sub:EveryQuote.Sub k absent old).
  { intros x g u. apply (skip_mono n w l AllSlots);[intros i a b;reflexivity|exact u]. }
  pose proof (diff k _ _ sub). pose proof (diff n good l valid).
  assert (total:size n good+Bad n w=n) by apply good_total.
  change (size k old+Bad n w<=n-size n l+size k absent). lia.
Qed.

Lemma unchanged n w v :
    size n (fun i => sameN (w i) (v i))+size n (Changed w v)=n.
Proof.
  induction n as [|n ih];[reflexivity|].
  assert (e:Changed w v n=negb (sameN (w n) (v n))) by reflexivity.
  cbn [size]. rewrite e. destruct (sameN (w n) (v n));cbn;lia.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  intros k n w l p a [q [cap [v [ext spent]]]].
  destruct (proj1 (guard_law _ _ _ _ _) (ex_intro _ v ext)) as [valid req].
  pose (kept:=fun i => sameN (w i) (v i)).
  assert (ext2:Extension k n w kept q v).
  { split;[intros i r h;apply Nat.eqb_eq;exact h|exact (proj2 ext)]. }
  destruct (proj1 (guard_law _ _ _ _ _) (ex_intro _ v ext2)) as [safe low].
  assert (g:size n kept<=size n (Good w)) by (apply subset_size;exact safe).
  assert (v1:Missing k n w<=Gaps k n w kept) by (apply rem_size;intros i r b;reflexivity).
  assert (v2:size n kept+size n (Changed w v)=n) by apply unchanged.
  pose proof (good_total n w).
  unfold Checks,both,leN,addN,Free,minus in *. split;[exact valid|]. repeat split;lia.
Qed.

Definition initial (s:Mark) c i := s i && (size i s <? c).

Lemma initial_count s c n : size n (initial s c) = Nat.min c (size n s).
Proof.
  induction n as [|n ih];[cbn;lia|]. cbn [size]. rewrite ih.
  unfold initial. destruct (size n s <? c) eqn:p;
    [apply Nat.ltb_lt in p|apply Nat.ltb_ge in p];destruct (s n);cbn;lia.
Qed.

Lemma grow n s t (sub:EveryQuote.Sub n s t) c (a:size n s<=c) (b:c<=size n t) :
    exists u,EveryQuote.Sub n s u /\ EveryQuote.Sub n u t /\ size n u=c.
Proof.
  pose (r:=fun i => t i && negb (s i)).
  pose (v:=initial r (c-size n s)).
  pose (u:=fun i => s i || v i).
  assert (yes:EveryQuote.Sub n s u).
  { intros i l p. apply Bool.orb_true_iff. left. exact p. }
  assert (prop:forall i,v i=true -> t i=true /\ s i=false).
  { intros i p. assert (g:r i=true) by exact (proj1 (proj1 (Bool.andb_true_iff _ _) p)).
    unfold r in g. rewrite Bool.andb_true_iff,Bool.negb_true_iff in g. exact g. }
  exists u. split;[exact yes|]. split.
  - intros i l p. destruct (proj1 (Bool.orb_true_iff _ _) p) as [x|x].
    + exact (sub _ l x).
    + exact (proj1 (prop i x)).
  - assert (remain:size n r+size n s=size n t) by exact (diff _ _ _ sub).
    assert (count:size n v=Nat.min (c-size n s) (size n r)) by apply initial_count.
    assert (e:size n (fun i => u i && negb (s i))=size n v).
    { apply sizes. intros i _. unfold u. destruct (v i) eqn:p.
      - rewrite (proj2 (prop _ p)). reflexivity.
      - destruct (s i);reflexivity. }
    pose proof (diff n u s yes). lia.
Qed.

Theorem sufficient_law : SufficientLaw.
Proof.
  intros k n w l p a [valid [space [conflict absent]]].
  destruct (preserve_law k n w l valid) as [t [more [safe [same cost]]]].
  pose proof (good_total n w) as total. pose proof (subset_size _ _ _ safe) as sub.
  pose proof (bounded n l) as lim. unfold leN,Free,minus,addN in space,conflict,absent,cost.
  pose (c:=Nat.max (size n t) (n-p)).
  destruct (grow _ _ _ safe c ltac:(unfold c;lia) ltac:(unfold c;lia)) as [u [fromT [good value]]].
  assert (enough:Gaps k n w u<=Free n u+a).
  { rewrite (sandwich _ _ _ _ _ fromT same). unfold Free,minus. unfold c in value. lia. }
  destruct (proj2 (guard_law k n w u a) (conj good enough)) as [v [f done]].
  assert (fixed:Fixed n w l v).
  { intros i g y. exact (f _ g (fromT _ g (more _ g y))). }
  assert (stable:EveryQuote.Sub n u (fun i => sameN (w i) (v i))).
  { intros i g y. apply Nat.eqb_eq. exact (f i g y). }
  pose proof (subset_size _ _ _ stable) as x. pose proof (unchanged n w v) as y.
  exists v. split;[split;assumption|]. unfold leN,c in *. lia.
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros k n w l p a. split;[apply necessary_law|].
  intro ok. exists a. split;[apply Nat.le_refl|exact (sufficient_law _ _ _ _ _ _ ok)].
Qed.

Theorem frontier_law : FrontierLaw.
Proof.
  intros k n w l p a. unfold iffP. rewrite (budget_law k n w l p a).
  unfold Checks,both,leN,MinAdd,MinTouch,minus,larger,addN.
  split;intros [s [x [y z]]];split;[assumption| |assumption|];repeat split;lia.
Qed.

Theorem veto_law : VetoLaw.
Proof.
  intros k n w l. split.
  - intros [p [a r]]. exact (proj1 (necessary_law _ _ _ _ _ _ r)).
  - intro safe. exists (MinTouch k n w),(MinAdd k n w l). apply frontier_law.
    split;[exact safe|]. split;[apply Nat.le_max_l|]. split;[apply Nat.le_refl|apply Nat.le_add_r].
Qed.

Theorem old_law : OldLaw.
Proof.
  intros k n w l p a. unfold iffP. rewrite (budget_law k n w l p a).
  unfold Checks,both,leN,MinAdd,MinOld,minus,larger,addN.
  split;[intros [s [x [y z]]]|intros [s [x y]]];split;[assumption| |assumption|];repeat split;lia.
Qed.

Theorem new_law : NewLaw.
Proof.
  intros k n w l p a. unfold iffP. rewrite (budget_law k n w l p a).
  unfold Checks,both,leN,MinAdd,minus,larger,addN.
  split;[intros [s [x [y z]]]|intros [s [x y]]];split;[assumption| |assumption|];repeat split;lia.
Qed.

Lemma fits_floor k n w l (safe:Safe n w l) : Bad n w+MinAdd k n w l<=MinTouch k n w.
Proof.
  pose proof (room_law k n w l safe) as s. unfold leN,addN in s.
  unfold MinAdd,MinTouch,minus,larger. lia.
Qed.

Theorem total_law : TotalLaw.
Proof.
  intros k n w l c. split.
  - intros [p [a [e r]]]. destruct (proj1 (frontier_law _ _ _ _ _ _) r) as [safe [_ [_ enough]]].
    split;[exact safe|exact (Nat.le_trans _ _ _ enough e)].
  - intros [safe e]. pose (p:=Bad n w). pose (a:=MinTouch k n w-p).
    pose proof (fits_floor k n w l safe) as b.
    assert (add:p+a=MinTouch k n w) by (unfold a,p;lia).
    assert (space:MinAdd k n w l<=a) by (unfold a,p;lia).
    exists p,a. split;[unfold addN;rewrite add;assumption|].
    apply frontier_law. split;[exact safe|]. split;[apply Nat.le_refl|].
    split;[exact space|]. unfold addN,leN. lia.
Qed.

Theorem segment_law : SegmentLaw.
Proof.
  intros k n w l p a. split.
  - intros [ok low]. destruct (proj1 (frontier_law _ _ _ _ _ _) ok) as [safe [old [more enough]]].
    split;[exact safe|]. split;[exact old|]. split;[exact more|].
    pose proof (fits_floor k n w l safe) as base. unfold leN,addN in old,more,enough.
    change (p+a=MinTouch k n w).
    destruct (le_dec (p+a) (MinTouch k n w)) as [smaller|smaller];[lia|].
    destruct (lt_dec (Bad n w) p) as [h|h].
    + assert (yes:Allows k n w l (p-1) a).
      { apply frontier_law. split;[assumption|]. unfold both,leN,addN. repeat split;lia. }
      assert (e:p=p-1) by exact (proj1 (low _ _ (Nat.le_sub_l _ _) (Nat.le_refl _) yes)). lia.
    + assert (yes:Allows k n w l p (a-1)).
      { apply frontier_law. split;[assumption|]. unfold both,leN,addN. repeat split;lia. }
      assert (e:a=a-1) by exact (proj2 (low _ _ (Nat.le_refl _) (Nat.le_sub_l _ _) yes)). lia.
  - intros [safe [old [more same]]]. split.
    + apply frontier_law. split;[exact safe|]. split;[exact old|]. split;[exact more|].
      unfold eqN,addN,leN in *. lia.
    + intros i j g less ok. destruct (proj1 (frontier_law _ _ _ _ _ _) ok) as [_ [_ [_ hi]]].
      unfold eqN,addN,leN,both in *. split;lia.
Qed.

Lemma no_lock n w : Safe n w NoLock.
Proof. intros i l z. discriminate. Qed.

Theorem same_cost_law : SameCostLaw.
Proof.
  intros k n w l c safe. unfold iffP.
  rewrite (total_law k n w l c),(total_law k n w NoLock c).
  split;intros [_ h];split;try assumption;apply no_lock.
Qed.

Lemma no_cost n w (b:Bad n w=0) l : Safe n w l.
Proof.
  intros i g any. change (Good w i=true). destruct (Good w i) eqn:h;[reflexivity|].
  assert (y:Wrong w i=true).
  { change (negb (Wrong w i)=false) in h. apply Bool.negb_false_iff. assumption. }
  pose proof (rank_lt i n _ g y) as s. unfold Bad in b. lia.
Qed.

Theorem append_law : AppendLaw.
Proof.
  intros k n w l a. unfold iffP. rewrite (budget_law k n w l zero a).
  unfold Checks,both,eqN,leN,zero,addN. split.
  - intros [_ [_ [x y]]]. split;lia.
  - intros [e g]. pose proof (no_cost n w e l) as p.
    pose proof (room_law k n w l p) as hi. unfold leN,addN in hi.
    split;[exact p|]. repeat split;lia.
Qed.

Theorem example_law : ExampleLaw.
Proof.
  assert (safe:Safe three Trio BothCopies).
  { intros i l x. change ((i <? 2)=true) in x. apply Nat.ltb_lt in x.
    apply good_iff. unfold Trio,choose,sameN,two.
    rewrite (proj2 (Nat.eqb_neq i 2) ltac:(lia)). discriminate. }
  assert (no:~Safe three Trio AllSlots).
  { intro h. pose proof (h 2 ltac:(change (2<3);lia) eq_refl) as bad. discriminate. }
  split.
  - apply budget_law. split;[apply no_lock|]. vm_compute. repeat split;lia.
  - split.
    + intro yes. pose proof (proj1 (proj2 (necessary_law _ _ _ _ _ _ yes))) as v.
      change (2<=1) in v. lia.
    + split.
      * apply budget_law. split;[exact safe|]. vm_compute. repeat split;lia.
      * intros p a yes. exact (no (proj1 (necessary_law _ _ _ _ _ _ yes))).
Qed.

Theorem block_law : BlockLaw.
Proof.
  intros n w l. unfold Blocked,eqB,off,iffP. rewrite DecisionTime.not_exists.
  split.
  - intros h i g y. specialize (h _ g). unfold andB in h. rewrite y in h.
    change (negb (Wrong w i)=true). apply Bool.negb_true_iff. exact h.
  - intros safe i g. destruct (l i) eqn:e;[|reflexivity].
    pose proof (safe i g e) as y. change (negb (Wrong w i)=true) in y.
    apply Bool.negb_true_iff in y. rewrite y. reflexivity.
Qed.

Theorem score_law : ScoreLaw.
Proof.
  intros k n w l p a. unfold iffP. rewrite (budget_law k n w l p a).
  unfold Checks,both. rewrite <-(block_law n w l).
  assert (z:forall (b:bool) (v:nat), 0<v -> (choose b v zero=zero <-> b=false)).
  { intros b v positive. destruct b;unfold choose,zero;intuition (discriminate || lia). }
  unfold Score,leN,eqN,eqB,below,addN,zero,off.
  rewrite !Nat.eq_add_0.
  rewrite (z _ one ltac:(unfold one;lia)), (z _ two ltac:(unfold two;lia)),
          (z _ four ltac:(unfold four;lia)), (z _ (power three) ltac:(change (0<8);lia)).
  rewrite !Nat.ltb_ge. reflexivity.
Qed.

Theorem independence_law : IndependenceLaw.
Proof. repeat split;reflexivity. Qed.

Theorem choices_law : ChoicesLaw.
Proof.
  assert (safe:Safe four FourRows BothCopies) by (apply block_law;reflexivity).
  split.
  - apply segment_law. split;[apply no_lock|]. vm_compute. repeat split;lia.
  - split.
    + apply segment_law. split;[apply no_lock|]. vm_compute. repeat split;lia.
    + split.
      * apply segment_law. split;[exact safe|]. vm_compute. repeat split;lia.
      * intro yes. pose proof (proj2 (score_law _ _ _ _ _ _) yes) as bad.
        change (2=0) in bad. discriminate.
Qed.

Lemma unpack b c d e f g h i :
   Pack b c d e=Pack f g h i <-> b=f /\ c=g /\ d=h /\ e=i.
Proof. destruct b,c,d,e,f,g,h,i;vm_compute;intuition discriminate. Qed.

Theorem decode_law : DecodeLaw.
Proof.
  intros k n w l p a h d f g.
  exact (unpack (Blocked n w l) (below (addN (Free n l) a) (Gaps k n w l)) (below p (Bad n w))
    (below (addN p a) (Missing k n w)) h d f g).
Qed.

Lemma four_bits b c d e : Pack b c d e<16.
Proof. destruct b,c,d,e;vm_compute;lia. Qed.

Theorem range_law : RangeLaw.
Proof.
  intros k n w l p a.
  exact (four_bits (Blocked n w l) (below (addN (Free n l) a) (Gaps k n w l)) (below p (Bad n w))
    (below (addN p a) (Missing k n w))).
Qed.

Theorem absent_law : AbsentLaw.
Proof.
  intros k n w l p a bad.
  destruct (proj1 (decode_law k n w l p a off lit lit off) bad) as [h [x [y z]]].
  pose proof (proj1 (block_law _ _ _) h) as safe.
  pose proof (room_law k n w l safe) as roomBound.
  unfold eqB,lit,off,below,addN in x,y,z.
  apply Nat.ltb_lt in x. apply Nat.ltb_lt in y. apply Nat.ltb_ge in z.
  unfold leN,addN in roomBound. lia.
Qed.
