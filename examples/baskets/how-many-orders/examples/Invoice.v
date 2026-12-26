From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime OmissionClock.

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

Fixpoint oneTest (n:nat) (p:nat -> bool) :=
  match n with 0 => false | S x => oneTest x p || p x end.

Lemma oneTest_sound n p : oneTest n p=true -> exists i,i<n /\ p i=true.
Proof.
  induction n as [|n ih];intro yes;[discriminate|].
  cbn [oneTest] in yes. apply Bool.orb_true_iff in yes. destruct yes as [yes|yes].
  - destruct (ih yes) as [i [h e]]. exists i. split;[lia|exact e].
  - exists n. split;[lia|exact yes].
Qed.

Definition strict m (r:View) :=
  allTests m (fun i => (r i <? m) &&
    allTests m (fun j => negb (sameN (r i) (r j)) || sameN i j)).
Definition served t k m d (f:Mark) :=
  allTests m (fun i => allTests (Ways t k) (fun b =>
    oneTest m (fun j => f j && Reads t d j (Trim t k d i b)))).
Lemma is_order m r (ok:strict m r=true) : Order m r.
Proof.
  unfold strict in ok. rewrite allTests_iff in ok. split.
  - intros i hi. apply Nat.ltb_lt. exact (proj1 (proj1 (Bool.andb_true_iff _ _) (ok i hi))).
  - intros i j hi hj e.
    pose proof (proj2 (proj1 (Bool.andb_true_iff _ _) (ok i hi))) as test.
    rewrite allTests_iff in test. specialize (test j hj). unfold sameN in test.
    unfold eqN in e. rewrite e,Nat.eqb_refl in test.
    apply Nat.eqb_eq. exact test.
Qed.

Lemma coverage t k m d f (ok:served t k m d f=true) : Covers t k m d f.
Proof.
  intros a lim [i [hi matchA]]. destruct (spread_law t k a lim) as [b [hb u]].
  pose proof (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) ok i hi) b hb) as h.
  destruct (oneTest_sound _ _ h) as [j [hj both']]. apply Bool.andb_true_iff in both'.
  destruct both' as [on yes]. exists j. split;[exact hj|]. split;[exact on|].
  intros x hx v. apply (proj1 (read_law _ _ _ _) yes x hx).
  apply Bool.andb_true_iff. exact (conj (u x hx v) (matchA x hx v)).
Qed.


Definition arranged (raw:Menu) (f:View) : Menu := fun j => raw (f j).
Definition thresholds t k b n d (h:View) :=
  allTests n (fun i =>
    Lock t k (b+n) d (Remaining b) (b+i) &&
    (sameN (h i) (Rise t k b n d i) &&
      allTests n (fun j => (j<=?i) || (h j<=?h i)))).
Definition Inventory t k b n raw f h total :=
  let d := arranged raw f in
  Order (b+n) f /\ FinalOnly t k (b+n) d (Remaining b) /\ Release t k b n d h /\
  Sorted b n h /\ Count b n h=total /\ Enumerates b n h /\
  (forall r,History t k b n d r <-> Allowed b n h r).

Theorem inventory t k b n raw f h total
    (a:strict (b+n) f=true) (u:served t k (b+n) (arranged raw f) (Remaining b)=true)
    (v:thresholds t k b n (arranged raw f) h=true) (e:Count b n h=total) :
    Inventory t k b n raw f h total.
Proof.
  set (d:=arranged raw f) in *.
  unfold thresholds in v. rewrite allTests_iff in v.
  assert (stable:FinalOnly t k (b+n) d (Remaining b)).
  { split;[exact (coverage _ _ _ _ _ u)|]. intros i hi on.
    apply present in on. unfold ltN in hi.
    pose proof (proj1 (proj1 (Bool.andb_true_iff _ _) (v (i-b) ltac:(lia)))) as x.
    cbn beta in x. replace (b+(i-b)) with i in x by lia.
    exact (proj1 (lock_law _ _ _ _ _ _) x). }
  assert (rel:Release t k b n d h).
  { intros i hi. pose proof (v i hi) as x. repeat rewrite Bool.andb_true_iff in x.
    destruct x as [_ [y _]]. unfold sameN in y. apply Nat.eqb_eq in y.
    rewrite y. exact (rise_law _ _ _ _ _ stable i hi). }
  assert (s:Sorted b n h).
  { split;[intros i hi;exact (proj1 (rel i hi))|].
    intros i j ij jn. unfold ltN in ij,jn.
    pose proof (v i ltac:(lia)) as x. repeat rewrite Bool.andb_true_iff in x.
    destruct x as [_ [_ y]]. rewrite allTests_iff in y. specialize (y j jn).
    rewrite (proj2 (Nat.leb_gt _ _) ij) in y. apply Nat.leb_le. exact y. }
  split;[exact (is_order _ _ a)|]. split;[exact stable|]. split;[exact rel|].
  split;[exact s|]. split;[exact e|]. split;[exact (count_law _ _ _ s)|].
  intro r. exact (history_law t k b n d h r (proj1 stable) rel).
Qed.

Definition labelOK b n h (f:View) z (r:View) :=
  allTests (b+n) (fun i => sameN (Unrank b n h z i) (r (f i))).
Definition Sample t k b n raw f h z r :=
  Order (b+n) r /\ z<Count b n h /\ Agree (b+n) (Unrank b n h z) (fun i => r (f i)) /\
    History t k b n (arranged raw f) (Unrank b n h z).

Theorem sample t k b n raw f h total (p:Inventory t k b n raw f h total)
    z r (lt:z<total) (ord:strict (b+n) r=true) (ag:labelOK b n h f z r=true) :
    Sample t k b n raw f h z r.
Proof.
  destruct p as [_ [_ [_ [_ [e [en lift]]]]]]. subst total. split;[exact (is_order _ _ ord)|].
  split;[exact lt|]. split.
  - unfold labelOK in ag. rewrite allTests_iff in ag. intros i hi.
    apply Nat.eqb_eq. exact (ag i hi).
  - exact (proj2 (lift _) (proj1 en z lt)).
Qed.

Definition Impossible t k b n raw f :=
  Order (b+n) f /\ forall r,~History t k b n (arranged raw f) r.

Lemma final_check t k b n d r (p:History t k b n d r) : FinalOnly t k (b+n) d (Remaining b).
Proof. apply (proj2 (reach_law _ _ _ _ _)). exists r. exact (conj (proj1 p) (proj2 (proj2 p))). Qed.

Theorem redundant t k b n raw f i (ord:strict (b+n) f=true) (hi:i<b+n) (held:b<=i)
    (u:Lock t k (b+n) (arranged raw f) (Remaining b) i=false) : Impossible t k b n raw f.
Proof.
  split;[exact (is_order _ _ ord)|]. intros r p.
  pose proof (proj2 (final_check _ _ _ _ _ _ p) i hi (proj2 (present _ _) held)) as h.
  pose proof (proj2 (lock_law _ _ _ _ _ _) h) as y. unfold eqB,lit in y. congruence.
Qed.

Definition emptyTest t b n d a :=
  allTests (b+n) (fun i => negb (Remaining b i && Reads t d i a)).

Theorem missing t k b n raw f a i (ord:strict (b+n) f=true) (hi:i<b+n) (small:size t a<=k)
    (yes:Reads t (arranged raw f) i a=true)
    (no:emptyTest t b n (arranged raw f) a=true) : Impossible t k b n raw f.
Proof.
  split;[exact (is_order _ _ ord)|]. intros r p.
  destruct (proj1 (final_check _ _ _ _ _ _ p) a small
    (ex_intro _ i (conj hi (proj1 (read_law _ _ _ _) yes)))) as [j [hj [on ok]]].
  pose proof (proj2 (read_law _ _ _ _) ok) as u. unfold eqB,lit in u,on.
  unfold emptyTest in no. rewrite allTests_iff in no. specialize (no j hj).
  rewrite on,u in no. discriminate.
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label0 (i : nat) : nat := nth i [3;4;0;1;2] 0.
Definition limit0 (i : nat) : nat := nth i [2;1;0] 0.
Theorem report_0 : Inventory 4 1 2 3 raw0 label0 limit0 15.
Proof. exact (inventory 4 1 2 3 raw0 label0 limit0 15 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank0_0 (i : nat) : nat := nth i [4;2;0;1;3] 0.
Theorem route_0_0 : Sample 4 1 2 3 raw0 label0 limit0 0 rank0_0.
Proof. exact (sample 4 1 2 3 raw0 label0 limit0 15 report_0 0 rank0_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank0_7 (i : nat) : nat := nth i [4;3;2;0;1] 0.
Theorem route_0_7 : Sample 4 1 2 3 raw0 label0 limit0 7 rank0_7.
Proof. exact (sample 4 1 2 3 raw0 label0 limit0 15 report_0 7 rank0_7 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank0_14 (i : nat) : nat := nth i [2;3;4;0;1] 0.
Theorem route_0_14 : Sample 4 1 2 3 raw0 label0 limit0 14 rank0_14.
Proof. exact (sample 4 1 2 3 raw0 label0 limit0 15 report_0 14 rank0_14 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label1 (i : nat) : nat := nth i [4;3;0;1;2] 0.
Definition limit1 (i : nat) : nat := nth i [2;2;0] 0.
Theorem report_1 : Inventory 4 1 2 3 raw1 label1 limit1 10.
Proof. exact (inventory 4 1 2 3 raw1 label1 limit1 10 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank1_0 (i : nat) : nat := nth i [4;3;0;2;1] 0.
Theorem route_1_0 : Sample 4 1 2 3 raw1 label1 limit1 0 rank1_0.
Proof. exact (sample 4 1 2 3 raw1 label1 limit1 10 report_1 0 rank1_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank1_5 (i : nat) : nat := nth i [3;4;0;2;1] 0.
Theorem route_1_5 : Sample 4 1 2 3 raw1 label1 limit1 5 rank1_5.
Proof. exact (sample 4 1 2 3 raw1 label1 limit1 10 report_1 5 rank1_5 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank1_9 (i : nat) : nat := nth i [2;3;4;1;0] 0.
Theorem route_1_9 : Sample 4 1 2 3 raw1 label1 limit1 9 rank1_9.
Proof. exact (sample 4 1 2 3 raw1 label1 limit1 10 report_1 9 rank1_9 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label2 (i : nat) : nat := nth i [0;1;4;3;2] 0.
Definition limit2 (i : nat) : nat := nth i [2;0] 0.
Theorem report_2 : Inventory 4 1 3 2 raw2 label2 limit2 10.
Proof. exact (inventory 4 1 3 2 raw2 label2 limit2 10 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank2_0 (i : nat) : nat := nth i [1;2;0;3;4] 0.
Theorem route_2_0 : Sample 4 1 3 2 raw2 label2 limit2 0 rank2_0.
Proof. exact (sample 4 1 3 2 raw2 label2 limit2 10 report_2 0 rank2_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank2_5 (i : nat) : nat := nth i [1;2;0;4;3] 0.
Theorem route_2_5 : Sample 4 1 3 2 raw2 label2 limit2 5 rank2_5.
Proof. exact (sample 4 1 3 2 raw2 label2 limit2 10 report_2 5 rank2_5 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank2_9 (i : nat) : nat := nth i [0;1;4;3;2] 0.
Theorem route_2_9 : Sample 4 1 3 2 raw2 label2 limit2 9 rank2_9.
Proof. exact (sample 4 1 3 2 raw2 label2 limit2 10 report_2 9 rank2_9 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label3 (i : nat) : nat := nth i [3;4;0;1;2] 0.
Definition test3 (i : nat) : bool := nth i [true;true;false;false] false.
Theorem report_3 : Impossible 4 2 2 3 raw3 label3.
Proof. exact (missing 4 2 2 3 raw3 label3 test3 0 eq_refl ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label4 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Theorem report_4 : Impossible 4 1 0 5 raw4 label4.
Proof. exact (redundant 4 1 0 5 raw4 label4 0 eq_refl ltac:(lia) ltac:(lia) eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [] []) false.
Definition label5 (i : nat) : nat := nth i [] 0.
Definition limit5 (i : nat) : nat := nth i [] 0.
Theorem report_5 : Inventory 0 0 0 0 raw5 label5 limit5 1.
Proof. exact (inventory 0 0 0 0 raw5 label5 limit5 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank5_0 (i : nat) : nat := nth i [] 0.
Theorem route_5_0 : Sample 0 0 0 0 raw5 label5 limit5 0 rank5_0.
Proof. exact (sample 0 0 0 0 raw5 label5 limit5 1 report_5 0 rank5_0 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[]] []) false.
Definition label6 (i : nat) : nat := nth i [0] 0.
Definition test6 (i : nat) : bool := nth i [] false.
Theorem report_6 : Impossible 0 0 1 0 raw6 label6.
Proof. exact (missing 0 0 1 0 raw6 label6 test6 0 eq_refl ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[];[];[]] []) false.
Definition label7 (i : nat) : nat := nth i [1;0;2] 0.
Definition limit7 (i : nat) : nat := nth i [2] 0.
Theorem report_7 : Inventory 0 1 2 1 raw7 label7 limit7 1.
Proof. exact (inventory 0 1 2 1 raw7 label7 limit7 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank7_0 (i : nat) : nat := nth i [1;0;2] 0.
Theorem route_7_0 : Sample 0 1 2 1 raw7 label7 limit7 0 rank7_0.
Proof. exact (sample 0 1 2 1 raw7 label7 limit7 1 report_7 0 rank7_0 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[false;true];[true;false]] []) false.
Definition label8 (i : nat) : nat := nth i [0;1] 0.
Definition limit8 (i : nat) : nat := nth i [0;0] 0.
Theorem report_8 : Inventory 2 1 0 2 raw8 label8 limit8 2.
Proof. exact (inventory 2 1 0 2 raw8 label8 limit8 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank8_0 (i : nat) : nat := nth i [1;0] 0.
Theorem route_8_0 : Sample 2 1 0 2 raw8 label8 limit8 0 rank8_0.
Proof. exact (sample 2 1 0 2 raw8 label8 limit8 2 report_8 0 rank8_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank8_1 (i : nat) : nat := nth i [0;1] 0.
Theorem route_8_1 : Sample 2 1 0 2 raw8 label8 limit8 1 rank8_1.
Proof. exact (sample 2 1 0 2 raw8 label8 limit8 2 report_8 1 rank8_1 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[true;false];[false;false]] []) false.
Definition label9 (i : nat) : nat := nth i [0;1] 0.
Definition limit9 (i : nat) : nat := nth i [0] 0.
Theorem report_9 : Inventory 2 5 1 1 raw9 label9 limit9 2.
Proof. exact (inventory 2 5 1 1 raw9 label9 limit9 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank9_0 (i : nat) : nat := nth i [1;0] 0.
Theorem route_9_0 : Sample 2 5 1 1 raw9 label9 limit9 0 rank9_0.
Proof. exact (sample 2 5 1 1 raw9 label9 limit9 2 report_9 0 rank9_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank9_1 (i : nat) : nat := nth i [0;1] 0.
Theorem route_9_1 : Sample 2 5 1 1 raw9 label9 limit9 1 rank9_1.
Proof. exact (sample 2 5 1 1 raw9 label9 limit9 2 report_9 1 rank9_1 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition label10 (i : nat) : nat := nth i [0;1;3;2] 0.
Definition limit10 (i : nat) : nat := nth i [1;0] 0.
Theorem report_10 : Inventory 4 1 2 2 raw10 label10 limit10 8.
Proof. exact (inventory 4 1 2 2 raw10 label10 limit10 8 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank10_0 (i : nat) : nat := nth i [1;3;0;2] 0.
Theorem route_10_0 : Sample 4 1 2 2 raw10 label10 limit10 0 rank10_0.
Proof. exact (sample 4 1 2 2 raw10 label10 limit10 8 report_10 0 rank10_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank10_4 (i : nat) : nat := nth i [1;2;0;3] 0.
Theorem route_10_4 : Sample 4 1 2 2 raw10 label10 limit10 4 rank10_4.
Proof. exact (sample 4 1 2 2 raw10 label10 limit10 8 report_10 4 rank10_4 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank10_7 (i : nat) : nat := nth i [0;1;3;2] 0.
Theorem route_10_7 : Sample 4 1 2 2 raw10 label10 limit10 7 rank10_7.
Proof. exact (sample 4 1 2 2 raw10 label10 limit10 8 report_10 7 rank10_7 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition label11 (i : nat) : nat := nth i [3;0;1;2] 0.
Definition limit11 (i : nat) : nat := nth i [1;1;0] 0.
Theorem report_11 : Inventory 4 1 1 3 raw11 label11 limit11 8.
Proof. exact (inventory 4 1 1 3 raw11 label11 limit11 8 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank11_0 (i : nat) : nat := nth i [3;2;0;1] 0.
Theorem route_11_0 : Sample 4 1 1 3 raw11 label11 limit11 0 rank11_0.
Proof. exact (sample 4 1 1 3 raw11 label11 limit11 8 report_11 0 rank11_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank11_4 (i : nat) : nat := nth i [2;3;0;1] 0.
Theorem route_11_4 : Sample 4 1 1 3 raw11 label11 limit11 4 rank11_4.
Proof. exact (sample 4 1 1 3 raw11 label11 limit11 8 report_11 4 rank11_4 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank11_7 (i : nat) : nat := nth i [1;2;3;0] 0.
Theorem route_11_7 : Sample 4 1 1 3 raw11 label11 limit11 7 rank11_7.
Proof. exact (sample 4 1 1 3 raw11 label11 limit11 8 report_11 7 rank11_7 ltac:(lia) eq_refl eq_refl). Qed.

Definition raw12 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true];[true;false;true;false];[true;true;false;false]] []) false.
Definition label12 (i : nat) : nat := nth i [0;1;2;3;4;5] 0.
Definition limit12 (i : nat) : nat := nth i [0;0;0;0;0;0] 0.
Theorem report_12 : Inventory 4 2 0 6 raw12 label12 limit12 720.
Proof. exact (inventory 4 2 0 6 raw12 label12 limit12 720 eq_refl eq_refl eq_refl eq_refl). Qed.
Definition rank12_0 (i : nat) : nat := nth i [5;4;3;2;1;0] 0.
Theorem route_12_0 : Sample 4 2 0 6 raw12 label12 limit12 0 rank12_0.
Proof. exact (sample 4 2 0 6 raw12 label12 limit12 720 report_12 0 rank12_0 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank12_360 (i : nat) : nat := nth i [4;5;3;2;1;0] 0.
Theorem route_12_360 : Sample 4 2 0 6 raw12 label12 limit12 360 rank12_360.
Proof. exact (sample 4 2 0 6 raw12 label12 limit12 720 report_12 360 rank12_360 ltac:(lia) eq_refl eq_refl). Qed.
Definition rank12_719 (i : nat) : nat := nth i [0;1;2;3;4;5] 0.
Theorem route_12_719 : Sample 4 2 0 6 raw12 label12 limit12 719 rank12_719.
Proof. exact (sample 4 2 0 6 raw12 label12 limit12 720 report_12 719 rank12_719 ltac:(lia) eq_refl eq_refl). Qed.
