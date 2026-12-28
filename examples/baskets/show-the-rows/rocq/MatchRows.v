From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups OmissionClock RuleBook SameScore Overcount EditPrice BatchChange.

Definition Venue : nat -> Menu -> Mark :=
fun k d => Together k d AllOn
.

Definition Shared : nat -> Menu -> nat -> Prop :=
fun k d x => allN (fun i => implies (ltN i k) (eqB (d i x) lit))
.

Definition Hole : nat -> Menu -> nat -> nat -> Prop :=
fun k d i x => both (ltN i k) (both (eqB (Venue k d x) lit) (eqB (d i x) off))
.

Definition Cross : nat -> Menu -> nat -> nat -> Prop :=
fun k d x y => someN (fun i => someN (fun j => both (neN i j)
    (both (Hole k d i x) (Hole k d j y))))
.

Definition RowToken : nat -> nat -> Menu -> nat -> nat -> Prop :=
fun k m d x y => both (ltN x m) (both (ltN y m)
   (either (both (eqN x y) (Shared k d x)) (Cross k d x y)))
.

Definition PairMask : nat -> nat -> Mark :=
fun x y z => orB (sameN z x) (sameN z y)
.

Definition Slice : nat -> Menu -> Mark -> Mark :=
fun k d s x => andB (Venue k d x) (s x)
.

Definition ExactRow : nat -> nat -> Menu -> Mark -> nat -> nat -> Prop :=
fun k m d s x y => EqualOn m (Slice k d s) (PairMask x y)
.

Definition Contains : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d s => someN (fun x => someN (fun y =>
   both (RowToken k m d x y) (both (eqB (s x) lit) (eqB (s y) lit))))
.

Definition Under : nat -> nat -> Menu -> Mark -> Prop :=
fun k m d u => someN (fun i => both (ltN i k) (EveryQuote.Sub m (d i) u))
.

Definition Basis : nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun n m h q b => eachMark (fun u => iffP (Meets n m h u) (Under q m b u))
.

Definition Narrowed : nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun n m h k d => eachMark (fun u => implies (EveryQuote.Sub m u (Venue k d))
   (iffP (Meets n m h u) (Under k m d u)))
.

Definition FullBatch : nat -> nat -> Menu -> Prop :=
fun k m d => both (Irredundant k m d) (First k m d AllOn)
.

Definition CoversAll : nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun n m h k d => allN (fun x => allN (fun y => implies (RowToken k m d x y)
    (someN (fun z => both (ltN z n) (ExactRow k m d (h z) x y)))))
.

Definition NoStrays : nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun n m h k d => allN (fun z => implies (ltN z n) (Contains k m d (h z)))
.

Definition Selects : nat -> nat -> Mark -> View -> Prop :=
fun k q t w => both (Fits k q w) (both (Separate k w)
  (both (allN (fun i => implies (ltN i k) (eqB (t (w i)) lit)))
    (allN (fun j => implies (ltN j q) (implies (eqB (t j) lit)
      (someN (fun i => both (ltN i k) (eqN (w i) j))))))))
.

Definition Selected : Menu -> View -> Menu :=
fun b w i => b (w i)
.

Definition PairCount : nat -> nat :=
fun k => sumN k (fun i => i)
.

Definition SerialPair : nat -> nat -> nat :=
fun i j => addN (PairCount j) i
.

Definition Ranked : nat -> nat -> nat -> nat -> Prop :=
fun k z i j => both (ltN i j) (both (ltN j k) (eqN z (SerialPair i j)))
.

Definition OmitSelf : nat -> Menu :=
fun k i x => andB (lower x k) (AllExcept i x)
.

Definition Realizable : nat -> nat -> nat -> Prop :=
fun n m k => someMenu (fun h => someMenu (fun d => both (FullBatch k m d)
   (Narrowed n m h k d)))
.

Definition ListsAll : nat -> nat -> Menu -> nat -> Menu -> Prop :=
fun n m h q b => both (allN (fun i => implies (ltN i q) (Minimal n m h (b i))))
  (eachMark (fun u => implies (Minimal n m h u)
     (someN (fun i => both (ltN i q) (EqualOn m (b i) u)))))
.

Definition Roster : nat -> nat -> Menu -> View -> Prop :=
fun k m d w => allN (fun i => implies (ltN i k)
   (both (ltN (w i) m) (Hole k d i (w i))))
.

Definition Printed : nat -> nat -> Menu -> Mark -> View -> nat -> Prop :=
fun k m d s w z => someN (fun i => someN (fun j => both (Ranked k z i j)
   (ExactRow k m d s (w i) (w j))))
.

Definition Register : nat -> nat -> Menu -> nat -> Menu -> View -> View -> Prop :=
fun n m h k d w r => both (Fits (PairCount k) n r)
    (both (allN (fun z => implies (ltN z (PairCount k)) (Printed k m d (h (r z)) w z)))
     (allN (fun x => allN (fun y => implies (ltN x (PairCount k))
       (implies (ltN y (PairCount k)) (implies
        (EqualOn m (Slice k d (h (r x))) (Slice k d (h (r y)))) (eqN x y)))))))
.

Definition Padded : nat -> nat -> View -> View -> Prop :=
fun n k w r => both (allN (fun z => implies (ltN z n)
   (both (ltN (w z) (r z)) (ltN (r z) k))))
  (allN (fun z => implies (ltN z (PairCount k)) (Ranked k z (w z) (r z))))
.

Definition PrintRows : View -> View -> Menu :=
fun w r z => PairMask (w z) (r z)
.

Definition Offices : nat -> nat -> nat -> Prop :=
fun n m k => someMenu (fun h => someN (fun q => someMenu (fun b =>
   someRead (fun t => someMap (fun w => both (ListsAll n m h q b)
     (both (Irredundant q m b) (both (First q m b t) (Selects k q t w))))))))
.

Definition VenueLaw : Prop :=
allN (fun k => allMenu (fun d => allN (fun x =>
  iffP (eqB (Venue k d x) lit) (someN (fun i => both (ltN i k) (eqB (d i x) lit))))))
.

Definition BasisLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun q => allMenu (fun b =>
  implies (Irredundant q m b) (iffP (Basis n m h q b) (ListsAll n m h q b)))))))
.

Definition LinkLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun q => allMenu (fun b => allN (fun k => eachMark (fun t => allMap (fun w =>
  implies (Basis n m h q b) (implies (Irredundant q m b) (implies (First q m b t)
   (implies (Selects k q t w) (both (FullBatch k m (Selected b w))
     (Narrowed n m h k (Selected b w))))))))))))))
.

Definition DisjointLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => allN (fun i => allN (fun j => allN (fun x =>
  implies (FullBatch k m d) (implies (ltN x m) (implies (Hole k d i x)
   (implies (Hole k d j x) (eqN i j))))))))))
.

Definition HoleLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => allN (fun i =>
  implies (FullBatch k m d) (implies (ltN i k) (someN (fun x => both (ltN x m) (Hole k d i x))))))))
.

Definition TokenLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (FullBatch k m d)
   (iffP (Contains k m d s) (Meets k m d s))))))
.

Definition SupplyLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d =>
  implies (FullBatch k m d) (implies (Narrowed n m h k d) (CoversAll n m h k d)))))))
.

Definition RowsLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d =>
  implies (FullBatch k m d)
   (iffP (Narrowed n m h k d) (both (CoversAll n m h k d) (NoStrays n m h k d))))))))
.

Definition CountLaw : Prop :=
allN (fun k =>
  eqN (times two (PairCount k)) (times k (minus k one)))
.

Definition RangeLaw : Prop :=
allN (fun k => allN (fun i => allN (fun j =>
  implies (ltN i j) (implies (ltN j k) (ltN (SerialPair i j) (PairCount k))))))
.

Definition DecodeLaw : Prop :=
allN (fun k => allN (fun z =>
  implies (ltN z (PairCount k)) (someN (fun i => someN (fun j => Ranked k z i j)))))
.

Definition UniqueLaw : Prop :=
allN (fun k => allN (fun z => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Ranked k z i j) (implies (Ranked k z x y) (both (eqN i x) (eqN j y)))))))))
.

Definition RosterLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d =>
  implies (FullBatch k m d) (someMap (fun w => Roster k m d w)))))
.

Definition RegisterLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (FullBatch k m d) (implies (CoversAll n m h k d)
    (implies (Roster k m d w) (someMap (fun r => Register n m h k d w r))))))))))
.

Definition LowerLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d =>
  implies (FullBatch k m d) (implies (CoversAll n m h k d) (leN (PairCount k) n)))))))
.

Definition PadLaw : Prop :=
allN (fun n => allN (fun k =>
  implies (leN two k) (implies (leN (PairCount k) n) (someMap (fun w => someMap (fun r => Padded n k w r))))))
.

Definition PrintLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k => allMap (fun w => allMap (fun r =>
  implies (leN two k) (implies (leN k m) (implies (leN (PairCount k) n)
   (implies (Padded n k w r) (Basis n m (PrintRows w r) k (OmitSelf k))))))))))
.

Definition BuildLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k =>
  implies (leN two k) (implies (leN k m) (implies (leN (PairCount k) n)
    (both (FullBatch k m (OmitSelf k)) (someMenu (fun h => Basis n m h k (OmitSelf k)))))))))
.

Definition BudgetLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k =>
  iffP (Realizable n m k)
   (both (leN two k) (both (leN k m) (leN (PairCount k) n))))))
.

Definition SeventeenLaw : Prop :=
both (eqN (PairCount seventeen) (times seventeen (times two four)))
   (both (Realizable (PairCount seventeen) seventeen seventeen)
    (allN (fun m => deny (Realizable (minus (PairCount seventeen) one) m seventeen))))
.

Definition OfficesLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k =>
  iffP (Offices n m k) (both (leN two k) (both (leN k m) (leN (PairCount k) n))))))
.

Definition BoundaryLaw : Prop :=
allN (fun n => allN (fun m =>
  iffP (Offices n m seventeen) (both (leN seventeen m) (leN (times seventeen (times two four)) n))))
.

Definition PickedLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d => allN (fun i =>
  implies (FullBatch k m d) (implies (Narrowed n m h k d)
   (implies (ltN i k) (Minimal n m h (d i))))))))))
.

Definition ReturnLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun q => allMenu (fun b => allN (fun k => eachMark (fun t => allMap (fun w =>
  implies (ListsAll n m h q b) (implies (Irredundant q m b) (implies (Selects k q t w)
    (iffP (First q m b t)
      (both (FullBatch k m (Selected b w))
       (both (CoversAll n m h k (Selected b w)) (NoStrays n m h k (Selected b w)))))))))))))))
.

Theorem venue_law : VenueLaw.
Proof.
  intros k d x. unfold Venue,Together,AllOn,andB,lit,iffP,eqB.
  rewrite DecisionTime.any_ok. reflexivity.
Qed.

Lemma subset_join m u v w (a:EveryQuote.Sub m u v) (b:EveryQuote.Sub m v w) :
    EveryQuote.Sub m u w.
Proof. intros i l y. apply b;[exact l|]. apply a;assumption. Qed.

Lemma equal_sets m u v (a:EveryQuote.Sub m u v) (b:EveryQuote.Sub m v u) :
    EqualOn m u v.
Proof.
  intros i l. specialize (a i l). specialize (b i l). unfold implies,eqB,lit in *.
  destruct (u i),(v i);intuition congruence.
Qed.

Theorem basis_law : BasisLaw.
Proof.
  intros n m h q b irr. split.
  - intro p.
    assert (hits:forall i,i<q -> Meets n m h (b i)).
    { intros i l. apply (proj2 (p _)). exists i. split;[assumption|intros x g y;exact y]. }
    split.
    + intros i l. split;[apply hits;exact l|]. intros v z r.
      destruct (proj1 (p _) z) as [j [g s]].
      assert (eq:j=i) by exact (irr j i g l (subset_join _ _ _ _ s r)).
      subst j. apply equal_sets;assumption.
    + intros u minimal. destruct (proj1 (p u) (proj1 minimal)) as [i [l a]].
      exists i. split;[assumption|]. apply (proj2 minimal);[apply hits|];assumption.
  - intros [all listed] u. split.
    + intro hit. destruct (EditPrice.small_law _ _ _ _ hit) as [v [f r]].
      destruct (listed _ f) as [i [l e]]. exists i. split;[exact l|].
      intros x g y. exact (r x g (eq_trans (eq_sym (e x g)) y)).
    + intros [i [l e]] z g. destruct (proj1 (all i l) z g) as [x [p [a c]]].
      exists x. split;[assumption|]. split;[exact a|exact (e x p c)].
Qed.

Lemma range_union k q b t w (sel:Selects k q t w) x :
    Venue k (Selected b w) x=true <-> Together q b t x=true.
Proof.
  destruct sel as [fit [sep [inside all]]].
  unfold Together at 1. rewrite DecisionTime.any_ok. split.
  - intro v. destruct (proj1 (venue_law _ _ _) v) as [i [l e]].
    exists (w i). split;[apply fit;assumption|]. apply Bool.andb_true_iff.
    split;[apply inside;assumption|exact e].
  - intros [j [g y]]. destruct (proj1 (Bool.andb_true_iff _ _) y) as [a e].
    destruct (all _ g a) as [i [l r]]. change (w i=j) in r. subst j.
    apply venue_law. exists i. split;assumption.
Qed.

Theorem link_law : LinkLaw.
Proof.
  intros n m h q b k t w list irr joint sel.
  destruct (proj1 (BatchChange.first_law _ _ _ _) joint) as [pair [pass forced]].
  pose proof (range_union k q b t w sel) as range.
  destruct sel as [fit [sep [inside all]]]. split.
  - split.
    + intros i j l r sub. apply sep;try assumption. apply irr;[apply fit|apply fit|];assumption.
    + apply BatchChange.first_law. split.
      * destruct pair as [x [y [l [g [ne [a c]]]]]].
        destruct (all _ l a) as [i [v ex]]. destruct (all _ g c) as [j [u ey]].
        exists i,j. split;[exact v|]. split;[exact u|]. split;[|split;reflexivity].
        intro e. apply ne. exact (eq_trans (eq_sym ex) (eq_trans (f_equal w e) ey)).
      * split;[intros i l z;reflexivity|]. intros i j [l [g [ne _]]] x r y.
        apply (forced (w i) (w j));[|assumption|exact (proj1 (range x) y)].
        split;[apply fit;assumption|]. split;[apply fit;assumption|]. split.
        -- intro e. exact (ne (sep _ _ l g e)).
        -- split;apply inside;assumption.
  - intros u sub. split.
    + intro hit. destruct (proj1 (list u) hit) as [j [l r]].
      assert (z:EveryQuote.Sub m (b j) (Together q b t)).
      { intros x g v. exact (proj1 (range x) (sub x g (r x g v))). }
      pose proof (pass j l (proj2 (BatchChange.fail_law _ _ _ _) z)) as y.
      destruct (all _ l y) as [i [g e]]. change (w i=j) in e. subst j.
      exists i. split;assumption.
    + intros [i [l r]]. apply (proj2 (list u)). exists (w i). split;[apply fit|];assumption.
Qed.

Lemma limits k m d (h:FullBatch k m d) : 2<=k /\ k<=m.
Proof. apply BatchChange.limit_law. exists d. exact h. Qed.

Theorem disjoint_law : DisjointLaw.
Proof.
  intros k m d i j x h l a b. destruct (Nat.eq_dec i j) as [e|e];[exact e|].
  assert (p:PairIn k AllOn i j).
  { split;[exact (proj1 a)|]. split;[exact (proj1 b)|]. split;[exact e|]. split;reflexivity. }
  pose proof (proj2 (proj2 (proj1 (BatchChange.first_law _ _ _ _) (proj2 h))) i j p x l
      (proj1 (proj2 a))) as y.
  unfold Joins in y. rewrite (proj2 (proj2 a)),(proj2 (proj2 b)) in y. discriminate.
Qed.

Lemma missing m u v (no:~EveryQuote.Sub m u v) :
    exists x,x<m /\ u x=true /\ v x=false.
Proof.
  destruct (anyIndex m (fun x => andB (u x) (notB (v x)))) eqn:a.
  - destruct (proj1 (DecisionTime.any_ok _ _) a) as [x [b c]].
    destruct (proj1 (Bool.andb_true_iff _ _) c) as [yes g].
    exists x. split;[exact b|]. split;[exact yes|apply Bool.negb_true_iff;exact g].
  - exfalso. apply no. apply inside_law. unfold FitsInside. rewrite a. reflexivity.
Qed.

Lemma included k (d:Menu) i m (l:i<k) : EveryQuote.Sub m (d i) (Venue k d).
Proof. intros x g yes. apply venue_law. exists i. split;assumption. Qed.

Theorem hole_law : HoleLaw.
Proof.
  intros k m d i h l. destruct (BatchChange.hole _ _ _ (proj1 (limits _ _ _ h)) (proj1 h) i l)
    as [x [b [v no]]]. exists x. split;[exact b|]. split;[exact l|]. split;assumption.
Qed.

Lemma classify k d x (on:Venue k d x=true) :
    Shared k d x \/ exists i,Hole k d i x.
Proof.
  destruct (FitsInside k AllOn (fun j => d j x)) eqn:h.
  - left. intros i l. exact (proj1 (inside_law _ _ _) h i l eq_refl).
  - right. assert (no:~EveryQuote.Sub k AllOn (fun j => d j x)).
    { intro p. exact (Bool.diff_false_true (eq_trans (eq_sym h) (proj2 (inside_law _ _ _) p))). }
    destruct (missing _ _ _ no) as [i [l [_ v]]]. exists i. split;[exact l|]. split;assumption.
Qed.

Lemma token_hit k m d x y i (h:FullBatch k m d)
    (a:RowToken k m d x y) (l:i<k) : d i x=true \/ d i y=true.
Proof.
  destruct a as [lx [ly [[_ p]|[u [v [ne [q r]]]]]]].
  - left. apply p. exact l.
  - destruct (d i x) eqn:e;[left;reflexivity|]. destruct (d i y) eqn:f;[right;reflexivity|].
    assert (b:u=i).
    { apply (disjoint_law k m d u i x h lx q). split;[exact l|].
      split;[exact (proj1 (proj2 q))|assumption]. }
    assert (c:v=i).
    { apply (disjoint_law k m d v i y h ly r). split;[exact l|].
      split;[exact (proj1 (proj2 r))|assumption]. }
    exfalso. exact (ne (eq_trans b (eq_sym c))).
Qed.

Theorem token_law : TokenLaw.
Proof.
  intros k m d s h. split.
  - intros [x [y [t [a b]]]] i l.
    destruct (token_hit k m d x y i h t l) as [z|z].
    + exists x. split;[exact (proj1 t)|]. split;assumption.
    + exists y. split;[exact (proj1 (proj2 t))|]. split;assumption.
  - intro row. assert (p:0<k) by (pose proof (proj1 (limits _ _ _ h));lia).
    destruct (row 0 p) as [x [l [a b]]].
    destruct (classify _ _ _ (included k d 0 m p x l a)) as [all|[i g]].
    + exists x,x. split;[|split;exact b]. split;[exact l|]. split;[exact l|]. left. split;[reflexivity|assumption].
    + destruct (row i (proj1 g)) as [y [r [c e]]].
      destruct (classify _ _ _ (included k d i m (proj1 g) y r c)) as [z|[j u]].
      * exists y,y. split;[|split;exact e]. split;[exact r|]. split;[exact r|]. left. split;[reflexivity|assumption].
      * assert (ne:i<>j) by (intro same;subst j;exact (Bool.diff_false_true (eq_trans (eq_sym (proj2 (proj2 u))) c))).
        exists x,y. split;[|split;assumption]. split;[exact l|]. split;[exact r|].
        right. exists i,j. split;[assumption|]. split;assumption.
Qed.

Lemma names x y z : PairMask x y z=true <-> z=x \/ z=y.
Proof. unfold PairMask,orB,sameN. rewrite Bool.orb_true_iff,!Nat.eqb_eq. reflexivity. Qed.

Lemma inside k d s z : Slice k d s z=true <-> Venue k d z=true /\ s z=true.
Proof. apply Bool.andb_true_iff. Qed.

Lemma names_live k m d x y (p:FullBatch k m d) (t:RowToken k m d x y) :
    Venue k d x=true /\ Venue k d y=true.
Proof.
  destruct t as [_ [_ [[e f]|[i [j [_ [a b]]]]]]].
  - change (x=y) in e. subst y. assert (l:0<k) by (pose proof (proj1 (limits _ _ _ p));lia).
    split;apply venue_law;exists 0;split;[exact l|apply f|exact l|apply f];exact l.
  - split;[exact (proj1 (proj2 a))|exact (proj1 (proj2 b))].
Qed.

Lemma touch n m h k d (b:Narrowed n m h k d) i (l:i<k) : Meets n m h (d i).
Proof.
  apply (proj2 (b _ (included _ _ _ _ l))). exists i. split;[exact l|intros x g v;exact v].
Qed.

Lemma absent n m h u (no:~Meets n m h u) :
    exists z,z<n /\ forall x,x<m -> h z x=true -> u x=false.
Proof.
  destruct (Accepts n m h (Opposite u)) eqn:e.
  - destruct (proj1 (witness_law _ _ _ _) e) as [i [l sub]].
    exists i. split;[exact l|]. intros x g z. apply Bool.negb_true_iff. exact (sub x g z).
  - exfalso. apply no. apply EditPrice.miss_law. unfold EditPrice.Miss. rewrite e. reflexivity.
Qed.

Theorem supply_law : SupplyLaw.
Proof.
  intros n m h k d p link x y t.
  pose (u:=fun z => Venue k d z && negb (PairMask x y z)).
  assert (sub:EveryQuote.Sub m u (Venue k d)).
  { intros i l v. exact (proj1 (proj1 (Bool.andb_true_iff _ _) v)). }
  assert (no:~Meets n m h u).
  { intro hit. destruct (proj1 (link _ sub) hit) as [i [l s]].
    destruct (token_hit _ _ _ _ _ _ p t l) as [a|a].
    - pose proof (s x (proj1 t) a) as b. unfold u in b.
      rewrite (proj2 (names x y x) (or_introl eq_refl)) in b. destruct (Venue k d x);discriminate.
    - pose proof (s y (proj1 (proj2 t)) a) as b. unfold u in b.
      rewrite (proj2 (names x y y) (or_intror eq_refl)) in b. destruct (Venue k d y);discriminate. }
  destruct (absent _ _ _ _ no) as [z [lost noz]].
  assert (small:EveryQuote.Sub m (Slice k d (h z)) (PairMask x y)).
  { intros v g b. destruct (proj1 (inside _ _ _ _) b) as [live on].
    pose proof (noz v g on) as a. unfold u in a. rewrite live in a.
    apply Bool.negb_false_iff. exact a. }
  assert (tap:forall i,i<k -> (d i x=true /\ h z x=true) \/ (d i y=true /\ h z y=true)).
  { intros i g. destruct (touch _ _ _ _ _ link i g z lost) as [v [r [hit sel]]].
    pose proof (proj2 (inside k d (h z) v) (conj (included _ _ _ _ g v r sel) hit)) as yes.
    destruct (proj1 (names _ _ _) (small v r yes)) as [e|e].
    - subst v. left. split;assumption.
    - subst v. right. split;assumption. }
  destruct (names_live _ _ _ _ _ p t) as [xLive yLive].
  assert (bothNames:h z x=true /\ h z y=true).
  { destruct t as [_ [_ [[e all]|[i [j [_ [a b]]]]]]].
    - change (x=y) in e. subst y. assert (l:0<k) by (pose proof (proj1 (limits _ _ _ p));lia).
      destruct (tap 0 l) as [[_ v]|[_ v]];split;exact v.
    - split.
      + destruct (tap j (proj1 b)) as [[_ v]|[w _]];[exact v|].
        exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym w) (proj2 (proj2 b))))).
      + destruct (tap i (proj1 a)) as [[w _]|[_ v]];[|exact v].
        exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym w) (proj2 (proj2 a))))). }
  exists z. split;[exact lost|]. apply equal_sets;[exact small|].
  intros v g b. apply inside. destruct (proj1 (names _ _ _) b) as [e|e];subst v.
  - exact (conj xLive (proj1 bothNames)).
  - exact (conj yLive (proj2 bothNames)).
Qed.

Theorem rows_law : RowsLaw.
Proof.
  intros n m h k d p. split.
  - intro link. split;[exact (supply_law _ _ _ _ _ p link)|].
    intros z l. apply (proj2 (token_law _ _ _ _ p)). intros i g.
    destruct (touch _ _ _ _ _ link i g z l) as [v [r [y e]]].
    exists v. split;[exact r|]. split;assumption.
  - intros [all each] u sub. split.
    + intro meets. destruct (Accepts k m d u) eqn:w;[exact (proj1 (witness_law _ _ _ _) w)|].
      assert (hit:Meets k m d (Opposite u)).
      { intros i g. assert (no:~EveryQuote.Sub m (d i) u).
        { intro h1. assert (bad:Accepts k m d u=true)
            by (apply witness_law;exists i;split;assumption). congruence. }
        destruct (missing m (d i) u no) as [v [r [a b]]].
        exists v. split;[exact r|]. split;[exact a|apply Bool.negb_true_iff;exact b]. }
      destruct (proj2 (token_law _ _ _ _ p) hit) as [x [y [t [a b]]]].
      destruct (all _ _ t) as [z [g e]]. destruct (meets z g) as [v [l [yv uv]]].
      assert (on:PairMask x y v=true).
      { rewrite <-(e v l). apply inside. split;[exact (sub _ l uv)|exact yv]. }
      assert (bad:Opposite u v=true).
      { destruct (proj1 (names _ _ _) on) as [eq|eq];subst v;assumption. }
      unfold Opposite in bad. rewrite uv in bad. discriminate.
    + intros [i [g s]] z l. destruct (each z l) as [x [y [t [a b]]]].
      destruct (token_hit _ _ _ _ _ _ p t g) as [f|f].
      * exists x. split;[exact (proj1 t)|]. split;[exact a|apply s;[exact (proj1 t)|assumption]].
      * exists y. split;[exact (proj1 (proj2 t))|]. split;[exact b|apply s;[exact (proj1 (proj2 t))|assumption]].
Qed.

Lemma step_count n : PairCount (S n)=PairCount n+n.
Proof. reflexivity. Qed.

Theorem count_law : CountLaw.
Proof.
  intro k. change (2*PairCount k=k*(k-1)).
  induction k as [|n ih];[reflexivity|]. rewrite step_count. destruct n;nia.
Qed.

Lemma increasing x y (h:x<=y) : PairCount x<=PairCount y.
Proof.
  induction y as [|n ih];[assert (x=0) by lia;subst;lia|].
  destruct (Nat.eq_dec x (S n)) as [e|e];[subst;lia|].
  specialize (ih ltac:(lia)). rewrite step_count. lia.
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros k i j l g. unfold ltN,SerialPair,addN in *.
  pose proof (increasing (S j) k g) as z. rewrite step_count in z. lia.
Qed.

Theorem decode_law : DecodeLaw.
Proof.
  intros k z. induction k as [|n ih];intro l.
  - inversion l.
  - unfold ltN in l. rewrite step_count in l. destruct (lt_dec z (PairCount n)) as [h|h].
    + destruct (ih h) as [i [j [a [g v]]]]. exists i,j. split;[exact a|].
      split;[unfold ltN in *;lia|exact v].
    + exists (z-PairCount n),n. unfold Ranked,both,ltN,eqN,SerialPair,addN. repeat split;lia.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros k z i j x y [l [g e]] [b [t w]].
  unfold eqN,SerialPair,addN,ltN in *.
  assert (j=y).
  { destruct (lt_dec j y) as [a|a].
    - pose proof (range_law y i j l a) as c. unfold ltN,SerialPair,addN in c. lia.
    - destruct (lt_dec y j) as [c|c];[|lia].
      pose proof (range_law j x y b c) as v. unfold ltN,SerialPair,addN in v. lia. }
  subst y. unfold both,eqN. split;lia.
Qed.

Theorem roster_law : RosterLaw.
Proof.
  intros k m d h.
  exact (LineItems.finite_choices k (fun i x => x<m /\ Hole k d i x) (fun i l => hole_law _ _ _ _ h l)).
Qed.

Lemma inject k m d w (p:FullBatch k m d) (labels:Roster k m d w) :
    Separate k w.
Proof.
  intros i j g l eq. pose proof (proj2 (labels j l)) as h.
  rewrite <-eq in h. exact (disjoint_law _ _ _ _ _ _ p (proj1 (labels i g)) (proj2 (labels i g)) h).
Qed.

Lemma distinct k m d w u v x y (p:FullBatch k m d) (labels:Roster k m d w)
    (a:Printed k m d u w x) (b:Printed k m d v w y)
    (eq:EqualOn m (Slice k d u) (Slice k d v)) : x=y.
Proof.
  destruct a as [i [j [[l [g e]] row]]]. destruct b as [r [s [[f [h t]] other]]].
  assert (same:EqualOn m (PairMask (w i) (w j)) (PairMask (w r) (w s))).
  { intros z zlt. exact (eq_trans (eq_sym (row z zlt)) (eq_trans (eq z zlt) (other z zlt))). }
  assert (pick:forall c,c<k -> (c=i \/ c=j) -> c=r \/ c=s).
  { intros c cl cond.
    assert (hit:PairMask (w i) (w j) (w c)=true).
    { apply names. destruct cond as [a|a];subst c;auto. }
    rewrite (same _ (proj1 (labels _ cl))) in hit.
    destruct (proj1 (names _ _ _) hit) as [z|z].
    - left. exact (inject _ _ _ _ p labels _ _ cl (Nat.lt_trans _ _ _ f h) z).
    - right. exact (inject _ _ _ _ p labels _ _ cl h z). }
  pose proof (pick i (Nat.lt_trans _ _ _ l g) (or_introl eq_refl)) as pi.
  pose proof (pick j g (or_intror eq_refl)) as pj.
  unfold ltN in *. assert (i=r) by lia. assert (j=s) by lia. subst r s.
  exact (eq_trans e (eq_sym t)).
Qed.

Theorem register_law : RegisterLaw.
Proof.
  intros n m h k d w p all labels.
  assert (witness:forall z,z<PairCount k -> exists r,r<n /\ Printed k m d (h r) w z).
  { intros z l. destruct (decode_law k z l) as [i [j g]].
    pose proof (labels i (Nat.lt_trans _ _ _ (proj1 g) (proj1 (proj2 g)))) as a.
    pose proof (labels j (proj1 (proj2 g))) as b.
    assert (token:RowToken k m d (w i) (w j)).
    { split;[exact (proj1 a)|]. split;[exact (proj1 b)|]. right. exists i,j.
      split;[exact (Nat.lt_neq _ _ (proj1 g))|]. split;[exact (proj2 a)|exact (proj2 b)]. }
    destruct (all _ _ token) as [r [v e]]. exists r. split;[assumption|]. exists i,j. split;assumption. }
  destruct (LineItems.finite_choices _ _ witness) as [r v]. exists r.
  split;[intros i l;exact (proj1 (v _ l))|].
  split;[intros i l;exact (proj2 (v _ l))|].
  intros x y a b eq. exact (distinct _ _ _ _ _ _ _ _ p labels (proj2 (v _ a)) (proj2 (v _ b)) eq).
Qed.

Theorem lower_law : LowerLaw.
Proof.
  intros n m h k d p all. destruct (roster_law _ _ _ p) as [w lab].
  destruct (register_law _ _ _ _ _ _ p all lab) as [r [fit [_ sep]]].
  apply RunNames.capacity_law. exists r. split;[assumption|].
  apply RunNames.label_law. intros i j g l eq. apply sep;try assumption.
  rewrite eq. intros x f. reflexivity.
Qed.

Theorem pad_law : PadLaw.
Proof.
  intros n k twoK cap. change (2<=k) in twoK.
  pose (valid:=fun z i j => i<j /\ j<k /\ (z<PairCount k -> Ranked k z i j)).
  assert (existsIJ:forall z,z<n -> exists i j,valid z i j).
  { intros z l. destruct (lt_dec z (PairCount k)) as [g|g].
    - destruct (decode_law _ _ g) as [i [j h]]. exists i,j.
      split;[exact (proj1 h)|]. split;[exact (proj1 (proj2 h))|intro;exact h].
    - exists 0,1. unfold valid. split;[lia|]. split;[lia|intro;lia]. }
  destruct (LineItems.finite_choices n (fun z i => exists j,valid z i j) existsIJ) as [w a].
  destruct (LineItems.finite_choices n (fun z j => valid z (w z) j) a) as [r b].
  exists w,r. split.
  - intros i l. split;[exact (proj1 (b _ l))|exact (proj1 (proj2 (b _ l)))].
  - intros z g. exact (proj2 (proj2 (b z (Nat.lt_le_trans _ _ _ g cap))) g).
Qed.

Lemma omit_iff k i x : OmitSelf k i x=true <-> x<k /\ i<>x.
Proof.
  unfold OmitSelf,lower,andB,AllExcept,notB,sameN.
  rewrite Bool.andb_true_iff,Nat.ltb_lt,Bool.negb_true_iff,Nat.eqb_neq. reflexivity.
Qed.

Lemma has_pair n k w r i j (book:Padded n k w r)
    (cap:PairCount k<=n) (a:i<k) (b:j<k) (ne:i<>j) :
    exists z,z<n /\ ((w z=i /\ r z=j) \/ (w z=j /\ r z=i)).
Proof.
  assert (go:forall x y,x<y -> y<k -> exists z,z<n /\ w z=x /\ r z=y).
  { intros x y l g. pose proof (range_law _ _ _ l g) as v. exists (SerialPair x y).
    split;[exact (Nat.lt_le_trans _ _ _ v cap)|].
    apply (unique_law _ _ _ _ _ _ (proj2 book _ v)). split;[assumption|]. split;[assumption|reflexivity]. }
  destruct (lt_dec i j) as [p|p].
  - destruct (go i j p b) as [z [v h]]. exists z. split;[assumption|left;assumption].
  - destruct (go j i ltac:(lia) a) as [z [v h]]. exists z. split;[assumption|right;assumption].
Qed.

Theorem print_law : PrintLaw.
Proof.
  intros n m k w r twoK km cap book u. split.
  - intro h. destruct (Accepts k m (OmitSelf k) u) eqn:y1;[exact (proj1 (witness_law _ _ _ _) y1)|].
    assert (lost:forall i,i<k -> exists x,x<k /\ i<>x /\ u x=false).
    { intros i l.
      assert (no:~EveryQuote.Sub m (OmitSelf k i) u).
      { intro s. assert (ok:Accepts k m (OmitSelf k) u=true).
        { apply witness_law. exists i. split;assumption. } congruence. }
      destruct (missing _ _ _ no) as [x [_ [v e]]].
      apply omit_iff in v. exists x. split;[exact (proj1 v)|]. split;[exact (proj2 v)|exact e]. }
    destruct (lost 0 (Nat.lt_le_trans 0 2 k ltac:(lia) twoK)) as [x [g [_ ex]]].
    destruct (lost x g) as [y [b [ne ey]]].
    destruct (has_pair _ _ _ _ _ _ book cap g b ne) as [z [v pair]].
    destruct (h z v) as [j [_ [on yes]]]. change (u j=true) in yes.
    unfold PrintRows in on. apply names in on.
    destruct on as [e|e];destruct pair as [[a c]|[a c]];congruence.
  - intros [i [l s]] z v.
    destruct (proj1 book z v) as [a b]. pose proof (Nat.lt_trans _ _ _ a b) as g.
    destruct (Nat.eq_dec i (w z)) as [e|e].
    + assert (y:i<>r z) by (unfold ltN in a;lia).
      pose proof (Nat.lt_le_trans _ _ _ b km) as u1.
      exists (r z). split;[exact u1|]. split;[apply names;right;reflexivity|].
      apply s;[exact u1|]. apply omit_iff. split;assumption.
    + pose proof (Nat.lt_le_trans _ _ _ g km) as u1.
      exists (w z). split;[exact u1|]. split;[apply names;left;reflexivity|].
      apply s;[exact u1|]. apply omit_iff. split;assumption.
Qed.

Lemma outline k m (twoK:2<=k) (km:k<=m) : FullBatch k m (OmitSelf k).
Proof.
  split.
  - intros i j l g sub. destruct (Nat.eq_dec i j) as [e|e];[assumption|].
    pose proof (sub j (Nat.lt_le_trans _ _ _ g km) (proj2 (omit_iff _ _ _) (conj g e))) as y.
    apply omit_iff in y. exfalso. exact (proj2 y eq_refl).
  - apply BatchChange.first_law. split.
    + exists 0,1. unfold PairIn,both,ltN,neN,eqB,AllOn. repeat split;lia.
    + split;[intros i l z;reflexivity|]. intros i j pair x g live.
      destruct (proj1 (venue_law _ _ _) live) as [v [_ on]].
      pose proof (proj1 (proj1 (omit_iff _ _ _) on)) as a.
      apply Bool.orb_true_iff. destruct (Nat.eq_dec i x) as [e|e].
      * right. apply omit_iff. split;[assumption|]. intro y.
        exact (proj1 (proj2 (proj2 pair)) (eq_trans e (eq_sym y))).
      * left. apply omit_iff. split;assumption.
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n m k h g l. destruct (pad_law n k h l) as [w [r p]].
  split;[apply outline;assumption|]. exists (PrintRows w r). exact (print_law n m k w r h g l p).
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros n m k. split.
  - intros [h [d [p r]]]. destruct (limits k m d p) as [a b].
    split;[exact a|]. split;[exact b|].
    exact (lower_law _ _ _ _ _ p (supply_law _ _ _ _ _ p r)).
  - intros [a [b c]]. destruct (build_law _ _ _ a b c) as [p [h z]].
    exists h,(OmitSelf k). split;[assumption|]. intros u _. exact (z u).
Qed.

Theorem seventeen_law : SeventeenLaw.
Proof.
  split;[reflexivity|]. split.
  - apply budget_law. split;[change (2<=17);lia|]. split;apply Nat.le_refl.
  - intros m h. pose proof (proj2 (proj2 (proj1 (budget_law _ _ _) h))) as bad.
    change (136<=135) in bad. lia.
Qed.

Theorem offices_law : OfficesLaw.
Proof.
  intros n m k. split.
  - intros [h [q [b [t [w [rows [irr [joint sel]]]]]]]].
    apply budget_law. exists h,(Selected b w).
    exact (link_law n m h q b k t w (proj2 (basis_law _ _ _ _ _ irr) rows) irr joint sel).
  - intros [a [b c]]. destruct (build_law _ _ _ a b c) as [p [h z]].
    exists h,k,(OmitSelf k),AllOn,(fun i => i).
    split;[exact (proj1 (basis_law _ _ _ _ _ (proj1 p)) z)|].
    split;[exact (proj1 p)|]. split;[exact (proj2 p)|]. split;[intros i l;exact l|].
    split;[intros i j l g e;exact e|]. split;[intros i l;reflexivity|].
    intros i l _. exists i. split;[exact l|reflexivity].
Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  intros n m. split.
  - intro h. exact (proj2 (proj1 (offices_law _ _ _) h)).
  - intro h. apply offices_law. split;[change (2<=17);lia|exact h].
Qed.

Theorem picked_law : PickedLaw.
Proof.
  intros n m h k d i frame scope l. split;[exact (touch _ _ _ _ _ scope i l)|].
  intros u y s.
  destruct (proj1 (scope u (subset_join _ _ _ _ s (included _ _ _ _ l))) y) as [j [g e]].
  assert (same:j=i) by exact (proj1 frame j i g l (subset_join _ _ _ _ e s)).
  subst j. apply equal_sets;assumption.
Qed.

Theorem return_law : ReturnLaw.
Proof.
  intros n m h q b k t w list irr sel. pose proof (proj2 (basis_law _ _ _ _ _ irr) list) as full.
  split.
  - intro first. destruct (link_law _ _ _ _ _ _ _ _ full irr first sel) as [frame scope].
    split;[assumption|exact (proj1 (rows_law _ _ _ _ _ frame) scope)].
  - intros [frame evidence]. pose proof (proj2 (rows_law _ _ _ _ _ frame) evidence) as scope.
    destruct (proj1 (BatchChange.first_law _ _ _ _) (proj2 frame)) as [pair [_ forced]].
    pose proof (range_union k q b t w sel) as sameRange. destruct sel as [fit [sep [inside1 all]]].
    apply BatchChange.first_law. split.
    + destruct pair as [i [j [l [g [ne _]]]]].
      exists (w i),(w j). split;[apply fit;assumption|]. split;[apply fit;assumption|].
      split;[intro a;exact (ne (sep _ _ l g a))|]. split;apply inside1;assumption.
    + split.
      * intros j g failed. pose proof (proj1 (BatchChange.fail_law _ _ _ _) failed) as sub.
        assert (yes:EveryQuote.Sub m (b j) (Venue k (Selected b w))).
        { intros x r y. exact (proj2 (sameRange x) (sub x r y)). }
        destruct (proj1 (scope _ yes) (proj1 (proj1 list j g))) as [i [l e]].
        assert (same:w i=j) by exact (irr _ _ (fit _ l) g e).
        subst j. exact (inside1 _ l).
      * intros x y [l [g [ne [a c]]]] z r yes.
        destruct (all _ l a) as [i [ix ex]]. destruct (all _ g c) as [j [jy ey]].
        change (w i=x) in ex. change (w j=y) in ey. subst x y.
        apply (forced i j);[|assumption|exact (proj2 (sameRange z) yes)].
        split;[exact ix|]. split;[exact jy|]. split.
        -- intro e. exact (ne (f_equal w e)).
        -- split;reflexivity.
Qed.
