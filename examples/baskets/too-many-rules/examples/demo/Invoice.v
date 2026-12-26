From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Definition RowsMatch t m (d e : Menu) := forall i,i<m -> forall x,x<t -> d i x=e i x.

Lemma transport t k m d e r f (same:RowsMatch t m d e) (ord:Order m r)
    (ends:Ends t k m d r f) : Ends t k m e r f.
Proof.
  assert (swap:forall j,j<m -> forall a,Accept t d j a <-> Accept t e j a).
  { intros j l a. split;intros h x hx take;unfold Support.
    - rewrite <- (same j l x hx). exact (h x hx take).
    - rewrite (same j l x hx). exact (h x hx take). }
  destruct (proj1 (receipt_law _ _ _ _ _ _ ord) ends) as [cover why].
  apply (proj2 (receipt_law _ _ _ _ _ _ ord)). split.
  - intros a l [j [hj p]].
    destruct (cover a l (ex_intro _ j (conj hj (proj2 (swap _ hj a) p)))) as [i [hi [on ok]]].
    exists i. split;[exact hi|]. split;[exact on|exact (proj1 (swap _ hi a) ok)].
  - intros i li on. destruct (why i li on) as [a [[l [pass sole]] time]].
    exists a. split.
    + split;[exact l|]. split;[exact (proj1 (swap _ li a) pass)|].
      intros j hj ne v. exact (sole j hj ne (proj2 (swap _ hj a) v)).
    + intros j hj ne v. exact (time j hj ne (proj2 (swap _ hj a) v)).
Qed.

Definition sheetOK t k m (d : Menu) (p : View) :=
  allTests m (fun j => lower (p j) (Ways t k)) &&
    allTests (S m) (fun i => allTests t (fun x => Bool.eqb (d i x) (Copies t k p i x))).
Definition clockOK m (w r : View) :=
  allTests m (fun j => lower (r j) m && (sameN (w (r j)) j && sameN (r (w j)) j)).
Definition ContextOK t k m d p (w r : View) :=
  Fits m (Ways t k) p /\ RowsMatch t (S m) d (Copies t k p) /\ Order (S m) r /\
    forall j,j<S m -> w (r j)=j /\ r (w j)=j.

Theorem capture t k m d p w r
    (a:sheetOK t k m d p=true) (b:clockOK (S m) w r=true) : ContextOK t k m d p w r.
Proof.
  unfold sheetOK in a. apply Bool.andb_true_iff in a. destruct a as [y q].
  unfold clockOK in b. rewrite allTests_iff in b,y,q.
  assert (h:forall i,i<S m -> r i<S m /\ w (r i)=i /\ r (w i)=i).
  { intros i l. specialize (b i l). unfold sameN,lower in b.
    rewrite !Bool.andb_true_iff,!Nat.eqb_eq,Nat.ltb_lt in b. exact b. }
  split;[intros j l;apply Nat.ltb_lt;apply y;exact l|]. split.
  - intros i hi x hx. specialize (q i hi). rewrite allTests_iff in q.
    apply Bool.eqb_prop. apply q. exact hx.
  - split;[split|].
    + intros j l. exact (proj1 (h j l)).
    + intros i j hi hj eq. pose proof (proj1 (proj2 (h i hi))) as a.
      pose proof (proj1 (proj2 (h j hj))) as c. unfold eqN in *. congruence.
    + intros j l. exact (proj2 (h j l)).
Qed.

Definition Review t k m d p r q z valid :=
  (forall h,Lists (S m) h (Line t k m p) <-> q<=h) /\
  (forall h,Lists (S m) h (Missed t k m p r) <-> z<=h) /\
  (Ends t k (S m) d r FirstOnly <-> valid=true).

Theorem totals t k m d p w r (ctx:ContextOK t k m d p w r)
    q z valid (cost:Total (Ways t k) m p AllRows=q)
    (miss:Total (Ways t k) m p (Late r)=z) (bit:sameN z 0=valid) :
    Review t k m d p r q z valid.
Proof.
  destruct ctx as [fit [same [ord _]]]. subst q z valid.
  split;[intro h;exact (price_law t k m p h fit)|]. split.
  - intro h. exact (space_law _ _ _ _ h (missing_law t k m p r fit)).
  - transitivity (Ends t k (S m) (Copies t k p) r FirstOnly).
    + split;intro done.
      * exact (transport _ _ _ _ _ _ _ same ord done).
      * exact (transport _ _ _ _ _ _ _ (fun i l x u => eq_sym (same i l x u)) ord done).
    + exact (iff_trans (decision_law _ _ _ _ _ fit ord) (iff_sym (Nat.eqb_eq _ _))).
Qed.

Definition rowOK n m p a (w:View) (s:Mark) :=
  allTests n (fun b => lower (w b) m && Blocks p a b (w b)) &&
  (negb (s 0) && allTests m (fun j => Bool.eqb (s (S j)) (sameN (w (p j)) j))).

Theorem address n m p a w s z (valid:rowOK n m p a w s=true)
    (e:Serial n m (Blocks p a) w=z) : Page n m p a z s.
Proof.
  unfold rowOK in valid. rewrite !Bool.andb_true_iff,!allTests_iff,Bool.negb_true_iff in valid.
  destruct valid as [main [blank y]]. exists w. split.
  - intros b hb. specialize (main b hb). apply Bool.andb_true_iff in main.
    destruct main as [v h]. split;[apply Nat.ltb_lt;exact v|exact h].
  - split;[exact e|]. split;[exact blank|]. intros j hj.
    specialize (y j hj). apply Bool.eqb_prop in y.
    unfold iffP,eqB,successor,lit,eqN,sameN in *. rewrite y. apply Nat.eqb_eq.
Qed.

Definition Dispute t k m d p r s (trail:View) :=
  let a := Avoid (S m) FirstOnly 0 s in
  Missed t k m p r s /\ Order (S m) a /\ (forall j,j<S m -> trail (a j)=j /\ a (trail j)=j) /\
  ~Ends t k (S m) d a FirstOnly /\ forall u,Line t k m p u ->
    (Missed t k m p a u <-> EqualOn (S m) s u).

Theorem challenge t k m d p w r (ctx:ContextOK t k m d p w r)
    z y s (all:Page (Ways t k) m p AllRows z s)
    (late:Page (Ways t k) m p (Late r) y s) trail
    (chk:clockOK (S m) trail (Avoid (S m) FirstOnly 0 s)=true) :
    Dispute t k m d p r s trail.
Proof.
  destruct ctx as [fit [same rest]].
  destruct (challenge_law _ _ _ _ _ _ fit all) as [ord [bad unique]].
  split;[exact (proj2 (proj1 (missing_law _ _ _ _ _ fit) _ _ late))|].
  split;[exact ord|]. split.
  - intro j. intro l. unfold clockOK in chk. rewrite allTests_iff in chk.
    specialize (chk j l). unfold sameN in chk.
    rewrite !Bool.andb_true_iff,!Nat.eqb_eq in chk. exact (proj2 chk).
  - split.
    + intro ok. apply bad. exact (transport _ _ _ _ _ _ _ same ord ok).
    + intros u law. split.
      * intros [a h]. exact (proj1 (unique _ law) h).
      * intro e. split;[exact law|exact (proj2 (unique _ law) e)].
Qed.

Definition completeOK n m (p r:View) b :=
  lower b n && allTests m (fun j => negb (sameN (p j) b) || lower (r (S j)) (r 0)).

Theorem complete n m p r b (e:completeOK n m p r b=true) :
    b<n /\ forall j,j<m -> p j=b -> r (S j)<r 0.
Proof.
  unfold completeOK in e. rewrite Bool.andb_true_iff,allTests_iff in e.
  destruct e as [a c]. split;[apply Nat.ltb_lt;exact a|].
  intros j l eq. specialize (c j l). unfold sameN in c.
  rewrite eq,Nat.eqb_refl in c. apply Nat.ltb_lt. exact c.
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;true;true];[true;false;true];[true;true;false];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition block0 (i : nat) : nat := nth i [0;1;2;0;1;2] 0.
Definition order0 (i : nat) : nat := nth i [2;0;1;3;4;5;6] 0.
Definition time0 (i : nat) : nat := nth i [1;2;0;3;4;5;6] 0.
Theorem input_0 : ContextOK 3 1 6 raw0 block0 order0 time0.
Proof. exact (capture 3 1 6 raw0 block0 order0 time0 eq_refl eq_refl). Qed.
Theorem report_0 : Review 3 1 6 raw0 block0 time0 8 4 false.
Proof. exact (totals 3 1 6 raw0 block0 order0 time0 input_0 8 4 false eq_refl eq_refl eq_refl). Qed.
Definition pick0_0 (i : nat) : nat := nth i [0;4;2] 0.
Definition group0_0 (i : nat) : bool := nth i [false;true;false;true;false;true;false] false.
Definition probe0_0 (i : nat) : nat := nth i [2;4;6;0;1;3;5] 0.
Theorem whole_0_0 : Page 3 6 block0 AllRows 2 group0_0.
Proof. exact (address 3 6 block0 AllRows pick0_0 group0_0 2 eq_refl eq_refl). Qed.
Theorem part_0_0 : Page 3 6 block0 (Late time0) 0 group0_0.
Proof. exact (address 3 6 block0 (Late time0) pick0_0 group0_0 0 eq_refl eq_refl). Qed.
Theorem dispute_0_0 : Dispute 3 1 6 raw0 block0 time0 group0_0 probe0_0.
Proof. exact (challenge 3 1 6 raw0 block0 order0 time0 input_0 2 0 group0_0 whole_0_0 part_0_0 probe0_0 eq_refl). Qed.
Definition pick0_1 (i : nat) : nat := nth i [3;4;2] 0.
Definition group0_1 (i : nat) : bool := nth i [false;false;false;true;true;true;false] false.
Definition probe0_1 (i : nat) : nat := nth i [1;2;6;0;3;4;5] 0.
Theorem whole_0_1 : Page 3 6 block0 AllRows 6 group0_1.
Proof. exact (address 3 6 block0 AllRows pick0_1 group0_1 6 eq_refl eq_refl). Qed.
Theorem part_0_1 : Page 3 6 block0 (Late time0) 2 group0_1.
Proof. exact (address 3 6 block0 (Late time0) pick0_1 group0_1 2 eq_refl eq_refl). Qed.
Theorem dispute_0_1 : Dispute 3 1 6 raw0 block0 time0 group0_1 probe0_1.
Proof. exact (challenge 3 1 6 raw0 block0 order0 time0 input_0 6 2 group0_1 whole_0_1 part_0_1 probe0_1 eq_refl). Qed.
