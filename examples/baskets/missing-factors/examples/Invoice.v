From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime OmissionClock MissingFactors.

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

Definition factorsOK b n h (u w:View) :=
  allTests b (fun q => sameN (u q) (Choices b n h q)) &&
  allTests n (fun i => sameN (w i) (Width b h i)).
Definition Measured t k b n raw f h total u w :=
  Inventory t k b n raw f h total /\
  Certified t k b n (arranged raw f) h /\
  Agree b u (Mobile t k (b+n) (arranged raw f)) /\
  Agree n w (Width b h) /\ total*productTo u b=Factorial (b+n).

Theorem measured t k b n raw f h total u w
    (a:strict (b+n) f=true) (v:served t k (b+n) (arranged raw f) (Remaining b)=true)
    (z:thresholds t k b n (arranged raw f) h=true) (e:Count b n h=total)
    (ok:factorsOK b n h u w=true) : Measured t k b n raw f h total u w.
Proof.
  pose proof (inventory t k b n raw f h total a v z e) as inv.
  assert (cert:Certified t k b n (arranged raw f) h).
  { destruct inv as [_ [[cover _] [rel [sort _]]]]. exact (conj cover (conj rel sort)). }
  unfold factorsOK in ok. apply Bool.andb_true_iff in ok. destruct ok as [x y].
  rewrite allTests_iff in x,y.
  assert (data:forall i,i<b -> u i=Choices b n h i).
  { intros i hi. apply Nat.eqb_eq. exact (x _ hi). }
  split;[exact inv|]. split;[exact cert|]. split.
  - intros i hi. exact (eq_trans (data i hi)
      (eq_sym (available_law _ _ _ _ _ _ _ cert (Nat.lt_le_incl _ _ hi)))).
  - split.
    + intros i hi. apply Nat.eqb_eq. exact (y i hi).
    + rewrite <- e,(prod_ext _ _ _ data). exact (product_law b n h (proj2 (proj2 cert))).
Qed.

Definition Edge b n p raw f g v (x y:View) :=
  Adjacent b n p (arranged raw f) (arranged raw g) v /\
  (forall q,q<b -> q<>S p -> x q=y q) /\
  (forall i,i<b+n -> g i=f (v i)).

Theorem edge t k b n raw f g h l x y w z u r
    (a:Measured t k b n raw f h u x w) (c:Measured t k b n raw g l r y z)
    p v (small:S p<b) (o:strict (b+n) v=true)
    (seq:allTests b (fun i => sameN (v i) (Interchange p i))=true)
    (map:allTests (b+n) (fun i => sameN (g i) (f (v i)))=true) :
    Edge b n p raw f g v x y /\ u*x (S p)=r*y (S p).
Proof.
  rewrite allTests_iff in seq,map.
  assert (names:forall i,i<b+n -> g i=f (v i)).
  { intros i hi. apply Nat.eqb_eq. exact (map _ hi). }
  assert (adj:Adjacent b n p (arranged raw f) (arranged raw g) v).
  { split;[exact small|]. split;[exact (is_order _ _ o)|]. split.
    - intros i hi. apply Nat.eqb_eq. exact (seq i hi).
    - intros i hi j. unfold arranged. rewrite (names i hi). reflexivity. }
  destruct a as [inv [a [left _]]]. destruct c as [other [c [right _]]].
  split.
  - split;[exact adj|]. split;[|exact names]. intros i hi diff.
    exact (eq_trans (left i hi) (eq_trans
      (local_law _ _ _ _ _ _ _ _ _ adj (Nat.lt_le_incl _ _ hi) diff)
      (eq_sym (right i hi)))).
  - destruct inv as [_ [_ [_ [_ [ux _]]]]]. destruct other as [_ [_ [_ [_ [ry _]]]]].
    rewrite <- ux,<- ry,(left _ small),(right _ small).
    exact (swap_law _ _ _ _ _ _ _ _ _ _ adj a c).
Qed.

Definition RemovableRows t k b n raw f (members:Menu) :=
  Order (b+n) f /\ forall q,q<b -> forall i,i<b+n ->
    members q (f i)=Free t k (b+n) (arranged raw f) (Remaining q) i.

Definition membershipOK t k b n raw f (members:Menu) :=
  allTests b (fun q => allTests (b+n) (fun i =>
    Bool.eqb (members q (f i)) (Free t k (b+n) (arranged raw f) (Remaining q) i))).

Theorem membership t k b n raw f members
    (o:strict (b+n) f=true) (h:membershipOK t k b n raw f members=true) :
    RemovableRows t k b n raw f members.
Proof.
  split;[exact (is_order _ _ o)|].
  intros q hq i hi. apply Bool.eqb_prop.
  exact (proj1 (allTests_iff _ _) (proj1 (allTests_iff _ _) h q hq) i hi).
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label0_0 (i : nat) : nat := nth i [3;4;0;1;2] 0.
Definition wait0_0 (i : nat) : nat := nth i [2;1;0] 0.
Definition free0_0 (i : nat) : nat := nth i [4;2] 0.
Definition slots0_0 (i : nat) : nat := nth i [1;3;5] 0.
Theorem report_0_0 : Measured 4 1 2 3 raw0 label0_0 wait0_0 15 free0_0 slots0_0.
Proof. exact (measured 4 1 2 3 raw0 label0_0 wait0_0 15 free0_0 slots0_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks0_0 (i x : nat) : bool := nth x (nth i [[true;true;false;true;true];[true;false;false;false;true]] []) false.
Theorem rows_0_0 : RemovableRows 4 1 2 3 raw0 label0_0 marks0_0.
Proof. exact (membership 4 1 2 3 raw0 label0_0 marks0_0 eq_refl eq_refl). Qed.
Definition label0_1 (i : nat) : nat := nth i [4;3;0;1;2] 0.
Definition wait0_1 (i : nat) : nat := nth i [2;2;0] 0.
Definition free0_1 (i : nat) : nat := nth i [4;3] 0.
Definition slots0_1 (i : nat) : nat := nth i [1;2;5] 0.
Theorem report_0_1 : Measured 4 1 2 3 raw0 label0_1 wait0_1 10 free0_1 slots0_1.
Proof. exact (measured 4 1 2 3 raw0 label0_1 wait0_1 10 free0_1 slots0_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks0_1 (i x : nat) : bool := nth x (nth i [[true;true;false;true;true];[true;true;false;true;false]] []) false.
Theorem rows_0_1 : RemovableRows 4 1 2 3 raw0 label0_1 marks0_1.
Proof. exact (membership 4 1 2 3 raw0 label0_1 marks0_1 eq_refl eq_refl). Qed.
Definition link0 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Theorem pair_0 : Edge 2 3 0 raw0 label0_0 label0_1 link0 free0_0 free0_1 /\ 15 * free0_0 1 = 10 * free0_1 1.
Proof. exact (edge 4 1 2 3 raw0 label0_0 label0_1 wait0_0 wait0_1 free0_0 free0_1 slots0_0 slots0_1 15 10 report_0_0 report_0_1 0 link0 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label1_0 (i : nat) : nat := nth i [0;1;4;3;2] 0.
Definition wait1_0 (i : nat) : nat := nth i [2;0] 0.
Definition free1_0 (i : nat) : nat := nth i [4;3;1] 0.
Definition slots1_0 (i : nat) : nat := nth i [2;5] 0.
Theorem report_1_0 : Measured 4 1 3 2 raw1 label1_0 wait1_0 10 free1_0 slots1_0.
Proof. exact (measured 4 1 3 2 raw1 label1_0 wait1_0 10 free1_0 slots1_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks1_0 (i x : nat) : bool := nth x (nth i [[true;true;false;true;true];[false;true;false;true;true];[false;false;false;false;true]] []) false.
Theorem rows_1_0 : RemovableRows 4 1 3 2 raw1 label1_0 marks1_0.
Proof. exact (membership 4 1 3 2 raw1 label1_0 marks1_0 eq_refl eq_refl). Qed.
Definition label1_1 (i : nat) : nat := nth i [0;4;1;3;2] 0.
Definition wait1_1 (i : nat) : nat := nth i [2;0] 0.
Definition free1_1 (i : nat) : nat := nth i [4;3;1] 0.
Definition slots1_1 (i : nat) : nat := nth i [2;5] 0.
Theorem report_1_1 : Measured 4 1 3 2 raw1 label1_1 wait1_1 10 free1_1 slots1_1.
Proof. exact (measured 4 1 3 2 raw1 label1_1 wait1_1 10 free1_1 slots1_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks1_1 (i x : nat) : bool := nth x (nth i [[true;true;false;true;true];[false;true;false;true;true];[false;true;false;false;false]] []) false.
Theorem rows_1_1 : RemovableRows 4 1 3 2 raw1 label1_1 marks1_1.
Proof. exact (membership 4 1 3 2 raw1 label1_1 marks1_1 eq_refl eq_refl). Qed.
Definition link1 (i : nat) : nat := nth i [0;2;1;3;4] 0.
Theorem pair_1 : Edge 3 2 1 raw1 label1_0 label1_1 link1 free1_0 free1_1 /\ 10 * free1_0 2 = 10 * free1_1 2.
Proof. exact (edge 4 1 3 2 raw1 label1_0 label1_1 wait1_0 wait1_1 free1_0 free1_1 slots1_0 slots1_1 10 10 report_1_0 report_1_1 1 link1 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;true;true;true];[true;false;true;true];[true;true;false;false];[false;false;true;true];[false;true;true;false]] []) false.
Definition label2_0 (i : nat) : nat := nth i [3;4;0;1;2] 0.
Definition test2_0 (i : nat) : bool := nth i [true;true;false;false] false.
Theorem report_2_0 : Impossible 4 2 2 3 raw2 label2_0.
Proof. exact (missing 4 2 2 3 raw2 label2_0 test2_0 0 eq_refl ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.
Definition label2_1 (i : nat) : nat := nth i [4;3;0;1;2] 0.
Definition test2_1 (i : nat) : bool := nth i [true;true;false;false] false.
Theorem report_2_1 : Impossible 4 2 2 3 raw2 label2_1.
Proof. exact (missing 4 2 2 3 raw2 label2_1 test2_1 1 eq_refl ltac:(lia) ltac:(apply Nat.leb_le;reflexivity) eq_refl eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition label3_0 (i : nat) : nat := nth i [0;1;3;2] 0.
Definition wait3_0 (i : nat) : nat := nth i [1;0] 0.
Definition free3_0 (i : nat) : nat := nth i [3;1] 0.
Definition slots3_0 (i : nat) : nat := nth i [2;4] 0.
Theorem report_3_0 : Measured 4 1 2 2 raw3 label3_0 wait3_0 8 free3_0 slots3_0.
Proof. exact (measured 4 1 2 2 raw3 label3_0 wait3_0 8 free3_0 slots3_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks3_0 (i x : nat) : bool := nth x (nth i [[true;true;false;true];[false;true;false;false]] []) false.
Theorem rows_3_0 : RemovableRows 4 1 2 2 raw3 label3_0 marks3_0.
Proof. exact (membership 4 1 2 2 raw3 label3_0 marks3_0 eq_refl eq_refl). Qed.
Definition label3_1 (i : nat) : nat := nth i [1;0;3;2] 0.
Definition wait3_1 (i : nat) : nat := nth i [1;0] 0.
Definition free3_1 (i : nat) : nat := nth i [3;1] 0.
Definition slots3_1 (i : nat) : nat := nth i [2;4] 0.
Theorem report_3_1 : Measured 4 1 2 2 raw3 label3_1 wait3_1 8 free3_1 slots3_1.
Proof. exact (measured 4 1 2 2 raw3 label3_1 wait3_1 8 free3_1 slots3_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks3_1 (i x : nat) : bool := nth x (nth i [[true;true;false;true];[true;false;false;false]] []) false.
Theorem rows_3_1 : RemovableRows 4 1 2 2 raw3 label3_1 marks3_1.
Proof. exact (membership 4 1 2 2 raw3 label3_1 marks3_1 eq_refl eq_refl). Qed.
Definition link3 (i : nat) : nat := nth i [1;0;2;3] 0.
Theorem pair_3 : Edge 2 2 0 raw3 label3_0 label3_1 link3 free3_0 free3_1 /\ 8 * free3_0 1 = 8 * free3_1 1.
Proof. exact (edge 4 1 2 2 raw3 label3_0 label3_1 wait3_0 wait3_1 free3_0 free3_1 slots3_0 slots3_1 8 8 report_3_0 report_3_1 0 link3 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;true;true];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition label4_0 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition wait4_0 (i : nat) : nat := nth i [1;1;1] 0.
Definition free4_0 (i : nat) : nat := nth i [5;1] 0.
Definition slots4_0 (i : nat) : nat := nth i [2;3;4] 0.
Theorem report_4_0 : Measured 3 1 2 3 raw4 label4_0 wait4_0 24 free4_0 slots4_0.
Proof. exact (measured 3 1 2 3 raw4 label4_0 wait4_0 24 free4_0 slots4_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks4_0 (i x : nat) : bool := nth x (nth i [[true;true;true;true;true];[false;true;false;false;false]] []) false.
Theorem rows_4_0 : RemovableRows 3 1 2 3 raw4 label4_0 marks4_0.
Proof. exact (membership 3 1 2 3 raw4 label4_0 marks4_0 eq_refl eq_refl). Qed.
Definition label4_1 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Definition wait4_1 (i : nat) : nat := nth i [2;2;2] 0.
Definition free4_1 (i : nat) : nat := nth i [5;4] 0.
Definition slots4_1 (i : nat) : nat := nth i [1;2;3] 0.
Theorem report_4_1 : Measured 3 1 2 3 raw4 label4_1 wait4_1 6 free4_1 slots4_1.
Proof. exact (measured 3 1 2 3 raw4 label4_1 wait4_1 6 free4_1 slots4_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks4_1 (i x : nat) : bool := nth x (nth i [[true;true;true;true;true];[true;false;true;true;true]] []) false.
Theorem rows_4_1 : RemovableRows 3 1 2 3 raw4 label4_1 marks4_1.
Proof. exact (membership 3 1 2 3 raw4 label4_1 marks4_1 eq_refl eq_refl). Qed.
Definition link4 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Theorem pair_4 : Edge 2 3 0 raw4 label4_0 label4_1 link4 free4_0 free4_1 /\ 24 * free4_0 1 = 6 * free4_1 1.
Proof. exact (edge 3 1 2 3 raw4 label4_0 label4_1 wait4_0 wait4_1 free4_0 free4_1 slots4_0 slots4_1 24 6 report_4_0 report_4_1 0 link4 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;true;true];[false;true;true];[true;false;true];[true;true;false]] []) false.
Definition label5_0 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Definition wait5_0 (i : nat) : nat := nth i [2;2;2] 0.
Definition free5_0 (i : nat) : nat := nth i [5;4] 0.
Definition slots5_0 (i : nat) : nat := nth i [1;2;3] 0.
Theorem report_5_0 : Measured 3 1 2 3 raw5 label5_0 wait5_0 6 free5_0 slots5_0.
Proof. exact (measured 3 1 2 3 raw5 label5_0 wait5_0 6 free5_0 slots5_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks5_0 (i x : nat) : bool := nth x (nth i [[true;true;true;true;true];[true;false;true;true;true]] []) false.
Theorem rows_5_0 : RemovableRows 3 1 2 3 raw5 label5_0 marks5_0.
Proof. exact (membership 3 1 2 3 raw5 label5_0 marks5_0 eq_refl eq_refl). Qed.
Definition label5_1 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition wait5_1 (i : nat) : nat := nth i [1;1;1] 0.
Definition free5_1 (i : nat) : nat := nth i [5;1] 0.
Definition slots5_1 (i : nat) : nat := nth i [2;3;4] 0.
Theorem report_5_1 : Measured 3 1 2 3 raw5 label5_1 wait5_1 24 free5_1 slots5_1.
Proof. exact (measured 3 1 2 3 raw5 label5_1 wait5_1 24 free5_1 slots5_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks5_1 (i x : nat) : bool := nth x (nth i [[true;true;true;true;true];[false;true;false;false;false]] []) false.
Theorem rows_5_1 : RemovableRows 3 1 2 3 raw5 label5_1 marks5_1.
Proof. exact (membership 3 1 2 3 raw5 label5_1 marks5_1 eq_refl eq_refl). Qed.
Definition link5 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Theorem pair_5 : Edge 2 3 0 raw5 label5_0 label5_1 link5 free5_0 free5_1 /\ 6 * free5_0 1 = 24 * free5_1 1.
Proof. exact (edge 3 1 2 3 raw5 label5_0 label5_1 wait5_0 wait5_1 free5_0 free5_1 slots5_0 slots5_1 6 24 report_5_0 report_5_1 0 link5 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[false;true];[true;false];[false;false];[false;true];[true;false]] []) false.
Definition label6_0 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition wait6_0 (i : nat) : nat := nth i [3;3] 0.
Definition free6_0 (i : nat) : nat := nth i [5;4;3] 0.
Definition slots6_0 (i : nat) : nat := nth i [1;2] 0.
Theorem report_6_0 : Measured 2 1 3 2 raw6 label6_0 wait6_0 2 free6_0 slots6_0.
Proof. exact (measured 2 1 3 2 raw6 label6_0 wait6_0 2 free6_0 slots6_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks6_0 (i x : nat) : bool := nth x (nth i [[true;true;true;true;true];[false;true;true;true;true];[false;false;true;true;true]] []) false.
Theorem rows_6_0 : RemovableRows 2 1 3 2 raw6 label6_0 marks6_0.
Proof. exact (membership 2 1 3 2 raw6 label6_0 marks6_0 eq_refl eq_refl). Qed.
Definition label6_1 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Definition wait6_1 (i : nat) : nat := nth i [3;3] 0.
Definition free6_1 (i : nat) : nat := nth i [5;4;3] 0.
Definition slots6_1 (i : nat) : nat := nth i [1;2] 0.
Theorem report_6_1 : Measured 2 1 3 2 raw6 label6_1 wait6_1 2 free6_1 slots6_1.
Proof. exact (measured 2 1 3 2 raw6 label6_1 wait6_1 2 free6_1 slots6_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks6_1 (i x : nat) : bool := nth x (nth i [[true;true;true;true;true];[true;false;true;true;true];[false;false;true;true;true]] []) false.
Theorem rows_6_1 : RemovableRows 2 1 3 2 raw6 label6_1 marks6_1.
Proof. exact (membership 2 1 3 2 raw6 label6_1 marks6_1 eq_refl eq_refl). Qed.
Definition link6 (i : nat) : nat := nth i [1;0;2;3;4] 0.
Theorem pair_6 : Edge 3 2 0 raw6 label6_0 label6_1 link6 free6_0 free6_1 /\ 2 * free6_0 1 = 2 * free6_1 1.
Proof. exact (edge 2 1 3 2 raw6 label6_0 label6_1 wait6_0 wait6_1 free6_0 free6_1 slots6_0 slots6_1 2 2 report_6_0 report_6_1 0 link6 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[];[];[]] []) false.
Definition label7_0 (i : nat) : nat := nth i [1;0;2] 0.
Definition wait7_0 (i : nat) : nat := nth i [2] 0.
Definition free7_0 (i : nat) : nat := nth i [3;2] 0.
Definition slots7_0 (i : nat) : nat := nth i [1] 0.
Theorem report_7_0 : Measured 0 0 2 1 raw7 label7_0 wait7_0 1 free7_0 slots7_0.
Proof. exact (measured 0 0 2 1 raw7 label7_0 wait7_0 1 free7_0 slots7_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks7_0 (i x : nat) : bool := nth x (nth i [[true;true;true];[true;false;true]] []) false.
Theorem rows_7_0 : RemovableRows 0 0 2 1 raw7 label7_0 marks7_0.
Proof. exact (membership 0 0 2 1 raw7 label7_0 marks7_0 eq_refl eq_refl). Qed.
Definition label7_1 (i : nat) : nat := nth i [0;1;2] 0.
Definition wait7_1 (i : nat) : nat := nth i [2] 0.
Definition free7_1 (i : nat) : nat := nth i [3;2] 0.
Definition slots7_1 (i : nat) : nat := nth i [1] 0.
Theorem report_7_1 : Measured 0 0 2 1 raw7 label7_1 wait7_1 1 free7_1 slots7_1.
Proof. exact (measured 0 0 2 1 raw7 label7_1 wait7_1 1 free7_1 slots7_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks7_1 (i x : nat) : bool := nth x (nth i [[true;true;true];[false;true;true]] []) false.
Theorem rows_7_1 : RemovableRows 0 0 2 1 raw7 label7_1 marks7_1.
Proof. exact (membership 0 0 2 1 raw7 label7_1 marks7_1 eq_refl eq_refl). Qed.
Definition link7 (i : nat) : nat := nth i [1;0;2] 0.
Theorem pair_7 : Edge 2 1 0 raw7 label7_0 label7_1 link7 free7_0 free7_1 /\ 1 * free7_0 1 = 1 * free7_1 1.
Proof. exact (edge 0 0 2 1 raw7 label7_0 label7_1 wait7_0 wait7_1 free7_0 free7_1 slots7_0 slots7_1 1 1 report_7_0 report_7_1 0 link7 ltac:(lia) eq_refl eq_refl eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [] []) false.
Definition label8_0 (i : nat) : nat := nth i [] 0.
Definition wait8_0 (i : nat) : nat := nth i [] 0.
Definition free8_0 (i : nat) : nat := nth i [] 0.
Definition slots8_0 (i : nat) : nat := nth i [] 0.
Theorem report_8_0 : Measured 0 0 0 0 raw8 label8_0 wait8_0 1 free8_0 slots8_0.
Proof. exact (measured 0 0 0 0 raw8 label8_0 wait8_0 1 free8_0 slots8_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks8_0 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem rows_8_0 : RemovableRows 0 0 0 0 raw8 label8_0 marks8_0.
Proof. exact (membership 0 0 0 0 raw8 label8_0 marks8_0 eq_refl eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[false];[true]] []) false.
Definition label9_0 (i : nat) : nat := nth i [0;1] 0.
Theorem report_9_0 : Impossible 1 1 0 2 raw9 label9_0.
Proof. exact (redundant 1 1 0 2 raw9 label9_0 1 eq_refl ltac:(lia) ltac:(lia) eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true];[true;false;true;false];[true;true;false;false]] []) false.
Definition label10_0 (i : nat) : nat := nth i [0;1;2;3;4;5] 0.
Definition wait10_0 (i : nat) : nat := nth i [0;0;0;0;0;0] 0.
Definition free10_0 (i : nat) : nat := nth i [] 0.
Definition slots10_0 (i : nat) : nat := nth i [1;2;3;4;5;6] 0.
Theorem report_10_0 : Measured 4 2 0 6 raw10 label10_0 wait10_0 720 free10_0 slots10_0.
Proof. exact (measured 4 2 0 6 raw10 label10_0 wait10_0 720 free10_0 slots10_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition marks10_0 (i x : nat) : bool := nth x (nth i [] []) false.
Theorem rows_10_0 : RemovableRows 4 2 0 6 raw10 label10_0 marks10_0.
Proof. exact (membership 4 2 0 6 raw10 label10_0 marks10_0 eq_refl eq_refl). Qed.
