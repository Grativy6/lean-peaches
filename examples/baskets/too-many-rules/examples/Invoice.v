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

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;true;true];[true;false;true];[true;true;false];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition block1 (i : nat) : nat := nth i [0;1;2;0;1;2] 0.
Definition order1 (i : nat) : nat := nth i [1;4;0;2;3;5;6] 0.
Definition time1 (i : nat) : nat := nth i [2;0;3;4;1;5;6] 0.
Theorem input_1 : ContextOK 3 1 6 raw1 block1 order1 time1.
Proof. exact (capture 3 1 6 raw1 block1 order1 time1 eq_refl eq_refl). Qed.
Theorem report_1 : Review 3 1 6 raw1 block1 time1 8 0 true.
Proof. exact (totals 3 1 6 raw1 block1 order1 time1 input_1 8 0 true eq_refl eq_refl eq_refl). Qed.
Theorem clear_1 : 0 < 3 /\ forall i,i<6 -> block1 i=0 -> time1 (S i)<time1 0.
Proof. exact (complete 3 6 block1 time1 0 eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;true;true];[true;false;true];[true;true;false];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition block2 (i : nat) : nat := nth i [0;1;2;0;1;2] 0.
Definition order2 (i : nat) : nat := nth i [1;2;3;0;4;5;6] 0.
Definition time2 (i : nat) : nat := nth i [3;0;1;2;4;5;6] 0.
Theorem input_2 : ContextOK 3 1 6 raw2 block2 order2 time2.
Proof. exact (capture 3 1 6 raw2 block2 order2 time2 eq_refl eq_refl). Qed.
Theorem report_2 : Review 3 1 6 raw2 block2 time2 8 1 false.
Proof. exact (totals 3 1 6 raw2 block2 order2 time2 input_2 8 1 false eq_refl eq_refl eq_refl). Qed.
Definition pick2_0 (i : nat) : nat := nth i [3;4;5] 0.
Definition group2_0 (i : nat) : bool := nth i [false;false;false;false;true;true;true] false.
Definition probe2_0 (i : nat) : nat := nth i [1;2;3;0;4;5;6] 0.
Theorem whole_2_0 : Page 3 6 block2 AllRows 7 group2_0.
Proof. exact (address 3 6 block2 AllRows pick2_0 group2_0 7 eq_refl eq_refl). Qed.
Theorem part_2_0 : Page 3 6 block2 (Late time2) 0 group2_0.
Proof. exact (address 3 6 block2 (Late time2) pick2_0 group2_0 0 eq_refl eq_refl). Qed.
Theorem dispute_2_0 : Dispute 3 1 6 raw2 block2 time2 group2_0 probe2_0.
Proof. exact (challenge 3 1 6 raw2 block2 order2 time2 input_2 7 0 group2_0 whole_2_0 part_2_0 probe2_0 eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;false;false];[false;true;true];[true;false;true];[true;true;false];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition block3 (i : nat) : nat := nth i [0;1;2;0;1;2] 0.
Definition order3 (i : nat) : nat := nth i [0;1;2;3;4;5;6] 0.
Definition time3 (i : nat) : nat := nth i [0;1;2;3;4;5;6] 0.
Theorem input_3 : ContextOK 3 1 6 raw3 block3 order3 time3.
Proof. exact (capture 3 1 6 raw3 block3 order3 time3 eq_refl eq_refl). Qed.
Theorem report_3 : Review 3 1 6 raw3 block3 time3 8 8 false.
Proof. exact (totals 3 1 6 raw3 block3 order3 time3 input_3 8 8 false eq_refl eq_refl eq_refl). Qed.
Definition pick3_0 (i : nat) : nat := nth i [0;1;2] 0.
Definition group3_0 (i : nat) : bool := nth i [false;true;true;true;false;false;false] false.
Definition probe3_0 (i : nat) : nat := nth i [4;5;6;0;1;2;3] 0.
Theorem whole_3_0 : Page 3 6 block3 AllRows 0 group3_0.
Proof. exact (address 3 6 block3 AllRows pick3_0 group3_0 0 eq_refl eq_refl). Qed.
Theorem part_3_0 : Page 3 6 block3 (Late time3) 0 group3_0.
Proof. exact (address 3 6 block3 (Late time3) pick3_0 group3_0 0 eq_refl eq_refl). Qed.
Theorem dispute_3_0 : Dispute 3 1 6 raw3 block3 time3 group3_0 probe3_0.
Proof. exact (challenge 3 1 6 raw3 block3 order3 time3 input_3 0 0 group3_0 whole_3_0 part_3_0 probe3_0 eq_refl). Qed.
Definition pick3_1 (i : nat) : nat := nth i [3;4;5] 0.
Definition group3_1 (i : nat) : bool := nth i [false;false;false;false;true;true;true] false.
Definition probe3_1 (i : nat) : nat := nth i [1;2;3;0;4;5;6] 0.
Theorem whole_3_1 : Page 3 6 block3 AllRows 7 group3_1.
Proof. exact (address 3 6 block3 AllRows pick3_1 group3_1 7 eq_refl eq_refl). Qed.
Theorem part_3_1 : Page 3 6 block3 (Late time3) 7 group3_1.
Proof. exact (address 3 6 block3 (Late time3) pick3_1 group3_1 7 eq_refl eq_refl). Qed.
Theorem dispute_3_1 : Dispute 3 1 6 raw3 block3 time3 group3_1 probe3_1.
Proof. exact (challenge 3 1 6 raw3 block3 order3 time3 input_3 7 7 group3_1 whole_3_1 part_3_1 probe3_1 eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;true;false];[false;false;true];[false;false;true];[false;true;false]] []) false.
Definition block4 (i : nat) : nat := nth i [2;1;0;0;1] 0.
Definition order4 (i : nat) : nat := nth i [1;2;4;0;3;5] 0.
Definition time4 (i : nat) : nat := nth i [3;0;1;4;2;5] 0.
Theorem input_4 : ContextOK 3 2 5 raw4 block4 order4 time4.
Proof. exact (capture 3 2 5 raw4 block4 order4 time4 eq_refl eq_refl). Qed.
Theorem report_4 : Review 3 2 5 raw4 block4 time4 4 0 true.
Proof. exact (totals 3 2 5 raw4 block4 order4 time4 input_4 4 0 true eq_refl eq_refl eq_refl). Qed.
Theorem clear_4 : 2 < 3 /\ forall i,i<5 -> block4 i=2 -> time4 (S i)<time4 0.
Proof. exact (complete 3 5 block4 time4 2 eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [[false;false];[false;true];[true;false];[false;true];[true;false];[true;false]] []) false.
Definition block5 (i : nat) : nat := nth i [0;1;0;1;1] 0.
Definition order5 (i : nat) : nat := nth i [1;0;2;3;4;5] 0.
Definition time5 (i : nat) : nat := nth i [1;0;2;3;4;5] 0.
Theorem input_5 : ContextOK 2 1 5 raw5 block5 order5 time5.
Proof. exact (capture 2 1 5 raw5 block5 order5 time5 eq_refl eq_refl). Qed.
Theorem report_5 : Review 2 1 5 raw5 block5 time5 6 3 false.
Proof. exact (totals 2 1 5 raw5 block5 order5 time5 input_5 6 3 false eq_refl eq_refl eq_refl). Qed.
Definition pick5_0 (i : nat) : nat := nth i [2;1] 0.
Definition group5_0 (i : nat) : bool := nth i [false;false;true;true;false;false] false.
Definition probe5_0 (i : nat) : nat := nth i [1;4;5;0;2;3] 0.
Theorem whole_5_0 : Page 2 5 block5 AllRows 3 group5_0.
Proof. exact (address 2 5 block5 AllRows pick5_0 group5_0 3 eq_refl eq_refl). Qed.
Theorem part_5_0 : Page 2 5 block5 (Late time5) 0 group5_0.
Proof. exact (address 2 5 block5 (Late time5) pick5_0 group5_0 0 eq_refl eq_refl). Qed.
Theorem dispute_5_0 : Dispute 2 1 5 raw5 block5 time5 group5_0 probe5_0.
Proof. exact (challenge 2 1 5 raw5 block5 order5 time5 input_5 3 0 group5_0 whole_5_0 part_5_0 probe5_0 eq_refl). Qed.
Definition pick5_1 (i : nat) : nat := nth i [2;4] 0.
Definition group5_1 (i : nat) : bool := nth i [false;false;false;true;false;true] false.
Definition probe5_1 (i : nat) : nat := nth i [1;2;4;0;3;5] 0.
Theorem whole_5_1 : Page 2 5 block5 AllRows 5 group5_1.
Proof. exact (address 2 5 block5 AllRows pick5_1 group5_1 5 eq_refl eq_refl). Qed.
Theorem part_5_1 : Page 2 5 block5 (Late time5) 2 group5_1.
Proof. exact (address 2 5 block5 (Late time5) pick5_1 group5_1 2 eq_refl eq_refl). Qed.
Theorem dispute_5_1 : Dispute 2 1 5 raw5 block5 time5 group5_1 probe5_1.
Proof. exact (challenge 2 1 5 raw5 block5 order5 time5 input_5 5 2 group5_1 whole_5_1 part_5_1 probe5_1 eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[false;false];[false;true];[false;true]] []) false.
Definition block6 (i : nat) : nat := nth i [0;0] 0.
Definition order6 (i : nat) : nat := nth i [0;1;2] 0.
Definition time6 (i : nat) : nat := nth i [0;1;2] 0.
Theorem input_6 : ContextOK 2 1 2 raw6 block6 order6 time6.
Proof. exact (capture 2 1 2 raw6 block6 order6 time6 eq_refl eq_refl). Qed.
Theorem report_6 : Review 2 1 2 raw6 block6 time6 0 0 true.
Proof. exact (totals 2 1 2 raw6 block6 order6 time6 input_6 0 0 true eq_refl eq_refl eq_refl). Qed.
Theorem clear_6 : 1 < 2 /\ forall i,i<2 -> block6 i=1 -> time6 (S i)<time6 0.
Proof. exact (complete 2 2 block6 time6 1 eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition block7 (i : nat) : nat := nth i [] 0.
Definition order7 (i : nat) : nat := nth i [0] 0.
Definition time7 (i : nat) : nat := nth i [0] 0.
Theorem input_7 : ContextOK 0 0 0 raw7 block7 order7 time7.
Proof. exact (capture 0 0 0 raw7 block7 order7 time7 eq_refl eq_refl). Qed.
Theorem report_7 : Review 0 0 0 raw7 block7 time7 0 0 true.
Proof. exact (totals 0 0 0 raw7 block7 order7 time7 input_7 0 0 true eq_refl eq_refl eq_refl). Qed.
Theorem clear_7 : 0 < 1 /\ forall i,i<0 -> block7 i=0 -> time7 (S i)<time7 0.
Proof. exact (complete 1 0 block7 time7 0 eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[];[];[]] []) false.
Definition block8 (i : nat) : nat := nth i [0;0] 0.
Definition order8 (i : nat) : nat := nth i [0;1;2] 0.
Definition time8 (i : nat) : nat := nth i [0;1;2] 0.
Theorem input_8 : ContextOK 0 0 2 raw8 block8 order8 time8.
Proof. exact (capture 0 0 2 raw8 block8 order8 time8 eq_refl eq_refl). Qed.
Theorem report_8 : Review 0 0 2 raw8 block8 time8 2 2 false.
Proof. exact (totals 0 0 2 raw8 block8 order8 time8 input_8 2 2 false eq_refl eq_refl eq_refl). Qed.
Definition pick8_0 (i : nat) : nat := nth i [0] 0.
Definition group8_0 (i : nat) : bool := nth i [false;true;false] false.
Definition probe8_0 (i : nat) : nat := nth i [2;0;1] 0.
Theorem whole_8_0 : Page 1 2 block8 AllRows 0 group8_0.
Proof. exact (address 1 2 block8 AllRows pick8_0 group8_0 0 eq_refl eq_refl). Qed.
Theorem part_8_0 : Page 1 2 block8 (Late time8) 0 group8_0.
Proof. exact (address 1 2 block8 (Late time8) pick8_0 group8_0 0 eq_refl eq_refl). Qed.
Theorem dispute_8_0 : Dispute 0 0 2 raw8 block8 time8 group8_0 probe8_0.
Proof. exact (challenge 0 0 2 raw8 block8 order8 time8 input_8 0 0 group8_0 whole_8_0 part_8_0 probe8_0 eq_refl). Qed.
Definition pick8_1 (i : nat) : nat := nth i [1] 0.
Definition group8_1 (i : nat) : bool := nth i [false;false;true] false.
Definition probe8_1 (i : nat) : nat := nth i [1;0;2] 0.
Theorem whole_8_1 : Page 1 2 block8 AllRows 1 group8_1.
Proof. exact (address 1 2 block8 AllRows pick8_1 group8_1 1 eq_refl eq_refl). Qed.
Theorem part_8_1 : Page 1 2 block8 (Late time8) 1 group8_1.
Proof. exact (address 1 2 block8 (Late time8) pick8_1 group8_1 1 eq_refl eq_refl). Qed.
Theorem dispute_8_1 : Dispute 0 0 2 raw8 block8 time8 group8_1 probe8_1.
Proof. exact (challenge 0 0 2 raw8 block8 order8 time8 input_8 1 1 group8_1 whole_8_1 part_8_1 probe8_1 eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[false;false];[true;true];[true;true];[true;true]] []) false.
Definition block9 (i : nat) : nat := nth i [0;0;0] 0.
Definition order9 (i : nat) : nat := nth i [2;3;1;0] 0.
Definition time9 (i : nat) : nat := nth i [3;2;0;1] 0.
Theorem input_9 : ContextOK 2 0 3 raw9 block9 order9 time9.
Proof. exact (capture 2 0 3 raw9 block9 order9 time9 eq_refl eq_refl). Qed.
Theorem report_9 : Review 2 0 3 raw9 block9 time9 3 0 true.
Proof. exact (totals 2 0 3 raw9 block9 order9 time9 input_9 3 0 true eq_refl eq_refl eq_refl). Qed.
Theorem clear_9 : 0 < 1 /\ forall i,i<3 -> block9 i=0 -> time9 (S i)<time9 0.
Proof. exact (complete 1 3 block9 time9 0 eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[false;false];[false;false]] []) false.
Definition block10 (i : nat) : nat := nth i [0] 0.
Definition order10 (i : nat) : nat := nth i [0;1] 0.
Definition time10 (i : nat) : nat := nth i [0;1] 0.
Theorem input_10 : ContextOK 2 3 1 raw10 block10 order10 time10.
Proof. exact (capture 2 3 1 raw10 block10 order10 time10 eq_refl eq_refl). Qed.
Theorem report_10 : Review 2 3 1 raw10 block10 time10 1 1 false.
Proof. exact (totals 2 3 1 raw10 block10 order10 time10 input_10 1 1 false eq_refl eq_refl eq_refl). Qed.
Definition pick10_0 (i : nat) : nat := nth i [0] 0.
Definition group10_0 (i : nat) : bool := nth i [false;true] false.
Definition probe10_0 (i : nat) : nat := nth i [0;1] 0.
Theorem whole_10_0 : Page 1 1 block10 AllRows 0 group10_0.
Proof. exact (address 1 1 block10 AllRows pick10_0 group10_0 0 eq_refl eq_refl). Qed.
Theorem part_10_0 : Page 1 1 block10 (Late time10) 0 group10_0.
Proof. exact (address 1 1 block10 (Late time10) pick10_0 group10_0 0 eq_refl eq_refl). Qed.
Theorem dispute_10_0 : Dispute 2 3 1 raw10 block10 time10 group10_0 probe10_0.
Proof. exact (challenge 2 3 1 raw10 block10 order10 time10 input_10 0 0 group10_0 whole_10_0 part_10_0 probe10_0 eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [[false;false;false;false];[false;false;true;true];[true;false;false;true];[false;true;false;true];[true;true;false;false];[false;true;true;false];[true;false;true;false]] []) false.
Definition block11 (i : nat) : nat := nth i [0;2;1;5;3;4] 0.
Definition order11 (i : nat) : nat := nth i [0;1;2;3;4;5;6] 0.
Definition time11 (i : nat) : nat := nth i [0;1;2;3;4;5;6] 0.
Theorem input_11 : ContextOK 4 2 6 raw11 block11 order11 time11.
Proof. exact (capture 4 2 6 raw11 block11 order11 time11 eq_refl eq_refl). Qed.
Theorem report_11 : Review 4 2 6 raw11 block11 time11 1 1 false.
Proof. exact (totals 4 2 6 raw11 block11 order11 time11 input_11 1 1 false eq_refl eq_refl eq_refl). Qed.
Definition pick11_0 (i : nat) : nat := nth i [0;2;1;4;5;3] 0.
Definition group11_0 (i : nat) : bool := nth i [false;true;true;true;true;true;true] false.
Definition probe11_0 (i : nat) : nat := nth i [0;1;2;3;4;5;6] 0.
Theorem whole_11_0 : Page 6 6 block11 AllRows 0 group11_0.
Proof. exact (address 6 6 block11 AllRows pick11_0 group11_0 0 eq_refl eq_refl). Qed.
Theorem part_11_0 : Page 6 6 block11 (Late time11) 0 group11_0.
Proof. exact (address 6 6 block11 (Late time11) pick11_0 group11_0 0 eq_refl eq_refl). Qed.
Theorem dispute_11_0 : Dispute 4 2 6 raw11 block11 time11 group11_0 probe11_0.
Proof. exact (challenge 4 2 6 raw11 block11 order11 time11 input_11 0 0 group11_0 whole_11_0 part_11_0 probe11_0 eq_refl). Qed.

Definition raw12 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false];[true;true;true;false;false];[false;true;true;true;false]] []) false.
Definition block12 (i : nat) : nat := nth i [9;6] 0.
Definition order12 (i : nat) : nat := nth i [0;1;2] 0.
Definition time12 (i : nat) : nat := nth i [0;1;2] 0.
Theorem input_12 : ContextOK 5 2 2 raw12 block12 order12 time12.
Proof. exact (capture 5 2 2 raw12 block12 order12 time12 eq_refl eq_refl). Qed.
Theorem report_12 : Review 5 2 2 raw12 block12 time12 0 0 true.
Proof. exact (totals 5 2 2 raw12 block12 order12 time12 input_12 0 0 true eq_refl eq_refl eq_refl). Qed.
Theorem clear_12 : 0 < 10 /\ forall i,i<2 -> block12 i=0 -> time12 (S i)<time12 0.
Proof. exact (complete 10 2 block12 time12 0 eq_refl). Qed.
