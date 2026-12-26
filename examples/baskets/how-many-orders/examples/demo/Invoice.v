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
Definition rank0_11 (i : nat) : nat := nth i [3;4;1;0;2] 0.
Theorem route_0_11 : Sample 4 1 2 3 raw0 label0 limit0 11 rank0_11.
Proof. exact (sample 4 1 2 3 raw0 label0 limit0 15 report_0 11 rank0_11 ltac:(lia) eq_refl eq_refl). Qed.
