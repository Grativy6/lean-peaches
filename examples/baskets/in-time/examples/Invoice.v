From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime.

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
Definition excludes t m d (f:Mark) i a :=
  allTests m (fun j => sameN i j || (negb (Reads t d j a) || negb (f j))).
Definition future (r:View) i : Mark := fun j => r i <=? r j.
Definition valid t k m d r (f:Mark) (p:View) :=
  allTests m (fun i => negb (f i) ||
    ((p i <? Ways t k) &&
     (excludes t m d f i (Trim t k d i (p i)) &&
      excludes t m d (future r i) i (Trim t k d i (p i))))).
Definition Decision t k m d r (f:Mark) (p:View) :=
  Order m r /\ Ends t k m d r f /\
  forall i,i<m -> f i=true -> p i<Ways t k /\ Timely t k m d r f i (Trim t k d i (p i)).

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

Lemma no_rival t m d f i a (ok:excludes t m d f i a=true)
    j (hj:j<m) (ne:i<>j) (pass:Accept t d j a) : f j=false.
Proof.
  unfold excludes in ok. rewrite allTests_iff in ok. specialize (ok j hj).
  pose proof (proj2 (read_law _ _ _ _) pass) as h.
  unfold eqB,lit in h. unfold sameN in ok.
  rewrite (proj2 (Nat.eqb_neq _ _) ne),h in ok.
  apply Bool.negb_true_iff. exact ok.
Qed.

Theorem private_now t k m d f i b (hb:b<Ways t k)
    (x:excludes t m d f i (Trim t k d i b)=true) : Alone t k m d f i (Trim t k d i b).
Proof.
  split.
  - assert (sub:Sub t (Trim t k d i b) (card t k b)).
    { intros q h u. exact (proj1 (proj1 (Bool.andb_true_iff _ _) u)). }
    pose proof (EveryQuote.monotone _ _ _ sub). pose proof (size_law t k b hb) as price.
    unfold leN,least,eqN in *. lia.
  - split.
    + intros q h u. exact (proj2 (proj1 (Bool.andb_true_iff _ _) u)).
    + exact (no_rival _ _ _ _ _ _ x).
Qed.

Theorem certify t k m d r f p
    (a:strict m r=true) (b:served t k m d f=true) (c:valid t k m d r f p=true) :
    Decision t k m d r f p.
Proof.
  pose proof (is_order m r a) as ord.
  assert (good:forall i,i<m -> f i=true -> p i<Ways t k /\ Timely t k m d r f i (Trim t k d i (p i))).
  { intros i hi held. unfold valid in c. rewrite allTests_iff in c. specialize (c i hi).
    rewrite held in c. cbn [negb orb] in c.
    repeat rewrite Bool.andb_true_iff in c. destruct c as [hb [ok doNot]].
    apply Nat.ltb_lt in hb. split;[exact hb|].
    split;[exact (private_now _ _ _ _ _ _ _ hb ok)|].
    intros j hj ne pass. apply Nat.leb_gt. exact (no_rival _ _ _ _ _ _ doNot j hj ne pass). }
  split;[exact ord|]. split;[|exact good].
  apply (proj2 (receipt_law _ _ _ _ _ _ ord)).
  split;[exact (coverage _ _ _ _ _ b)|]. intros i hi hold.
  exists (Trim t k d i (p i)). exact (proj2 (good i hi hold)).
Qed.

Theorem wrong_list t k m d r f p (ok:Decision t k m d r f p) (z:Mark) i
    (hi:i<m) (bad:f i<>z i) : ~Ends t k m d r z.
Proof. intro no. apply bad. exact (eq_trans (eq_sym (proj1 (proj2 ok) i hi)) (no i hi)). Qed.

Theorem still_there t k m d f i j a (hj:j<m) (neq:i<>j) (yes:Reads t d j a=true)
    (keep:f j=true) : ~Alone t k m d f i a.
Proof.
  intro z. pose proof (proj2 (proj2 z) j hj neq (proj1 (read_law _ _ _ _) yes)) as h.
  unfold eqB,off in h. congruence.
Qed.

Theorem too_late t k m d r f i j b (hb:b<Ways t k)
    (x:excludes t m d f i (Trim t k d i b)=true)
    (hj:j<m) (ne:i<>j) (yes:Reads t d j (Trim t k d i b)=true) (delay:r i<=r j) :
    Alone t k m d f i (Trim t k d i b) /\ ~Timely t k m d r f i (Trim t k d i b).
Proof.
  split;[exact (private_now _ _ _ _ _ _ _ hb x)|].
  intro h. exact ((proj2 (Nat.nlt_ge _ _) delay) (proj2 h j hj ne (proj1 (read_law _ _ _ _) yes))).
Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[true;false;true]] []) false.
Definition rank0 (i : nat) : nat := nth i [0;1;2] 0.
Definition ending0 (i : nat) : bool := nth i [true;true;false] false.
Definition reasons0 (i : nat) : nat := nth i [2;0;0] 0.
Theorem report_0 : Decision 3 2 3 raw0 rank0 ending0 reasons0.
Proof. exact (certify 3 2 3 raw0 rank0 ending0 reasons0 eq_refl eq_refl eq_refl). Qed.
Theorem objection_0 : Alone 3 2 3 raw0 ending0 0 (Trim 3 2 raw0 0 0) /\ ~Timely 3 2 3 raw0 rank0 ending0 0 (Trim 3 2 raw0 0 0).
Proof. exact (too_late 3 2 3 raw0 rank0 ending0 0 2 0 ltac:(apply Nat.ltb_lt;reflexivity) eq_refl ltac:(lia) ltac:(lia) eq_refl ltac:(apply Nat.leb_le;reflexivity)). Qed.

Definition raw1 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;true;false];[true;false;true]] []) false.
Definition rank1 (i : nat) : nat := nth i [1;2;0] 0.
Definition ending1 (i : nat) : bool := nth i [true;true;false] false.
Definition reasons1 (i : nat) : nat := nth i [0;0;0] 0.
Theorem report_1 : Decision 3 2 3 raw1 rank1 ending1 reasons1.
Proof. exact (certify 3 2 3 raw1 rank1 ending1 reasons1 eq_refl eq_refl eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[true;false;false];[false;false;true];[false;true;true]] []) false.
Definition rank2 (i : nat) : nat := nth i [0;1;2] 0.
Definition ending2 (i : nat) : bool := nth i [true;false;true] false.
Definition reasons2 (i : nat) : nat := nth i [2;0;0] 0.
Theorem report_2 : Decision 3 1 3 raw2 rank2 ending2 reasons2.
Proof. exact (certify 3 1 3 raw2 rank2 ending2 reasons2 eq_refl eq_refl eq_refl). Qed.
Theorem objection_2 : Alone 3 1 3 raw2 ending2 0 (Trim 3 1 raw2 0 1) /\ ~Timely 3 1 3 raw2 rank2 ending2 0 (Trim 3 1 raw2 0 1).
Proof. exact (too_late 3 1 3 raw2 rank2 ending2 0 1 1 ltac:(apply Nat.ltb_lt;reflexivity) eq_refl ltac:(lia) ltac:(lia) eq_refl ltac:(apply Nat.leb_le;reflexivity)). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;false];[false;true]] []) false.
Definition rank3 (i : nat) : nat := nth i [0;1] 0.
Definition ending3 (i : nat) : bool := nth i [true;false] false.
Definition reasons3 (i : nat) : nat := nth i [1;0] 0.
Theorem report_3 : Decision 2 1 2 raw3 rank3 ending3 reasons3.
Proof. exact (certify 2 1 2 raw3 rank3 ending3 reasons3 eq_refl eq_refl eq_refl). Qed.
Theorem objection_3 : Alone 2 1 2 raw3 ending3 0 (Trim 2 1 raw3 0 0) /\ ~Timely 2 1 2 raw3 rank3 ending3 0 (Trim 2 1 raw3 0 0).
Proof. exact (too_late 2 1 2 raw3 rank3 ending3 0 1 0 ltac:(apply Nat.ltb_lt;reflexivity) eq_refl ltac:(lia) ltac:(lia) eq_refl ltac:(apply Nat.leb_le;reflexivity)). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition rank4 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition ending4 (i : nat) : bool := nth i [true;true;true;false] false.
Definition reasons4 (i : nat) : nat := nth i [1;2;3;0] 0.
Theorem report_4 : Decision 4 1 4 raw4 rank4 ending4 reasons4.
Proof. exact (certify 4 1 4 raw4 rank4 ending4 reasons4 eq_refl eq_refl eq_refl). Qed.
Theorem objection_4 : ~Alone 4 1 4 raw4 ending4 0 (Trim 4 1 raw4 0 0).
Proof. exact (still_there 4 1 4 raw4 ending4 0 1 (Trim 4 1 raw4 0 0) ltac:(lia) ltac:(lia) eq_refl eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition rank5 (i : nat) : nat := nth i [0;1;2;3] 0.
Definition ending5 (i : nat) : bool := nth i [false;false;true;true] false.
Definition reasons5 (i : nat) : nat := nth i [0;0;0;1] 0.
Theorem report_5 : Decision 4 1 4 raw5 rank5 ending5 reasons5.
Proof. exact (certify 4 1 4 raw5 rank5 ending5 reasons5 eq_refl eq_refl eq_refl). Qed.
Definition wanted5 (i : nat) : bool := nth i [true;true;true;false] false.
Theorem objection_5 : ~Ends 4 1 4 raw5 rank5 wanted5.
Proof. exact (wrong_list 4 1 4 raw5 rank5 ending5 reasons5 report_5 wanted5 0 ltac:(lia) ltac:(discriminate)). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition rank6 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition ending6 (i : nat) : bool := nth i [true;true;true;false] false.
Definition reasons6 (i : nat) : nat := nth i [1;2;3;0] 0.
Theorem report_6 : Decision 4 1 4 raw6 rank6 ending6 reasons6.
Proof. exact (certify 4 1 4 raw6 rank6 ending6 reasons6 eq_refl eq_refl eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[false;false;true;true];[false;true;false;true];[false;true;true;false];[true;false;false;true]] []) false.
Definition rank7 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition ending7 (i : nat) : bool := nth i [true;true;true;true] false.
Definition reasons7 (i : nat) : nat := nth i [0;1;3;2] 0.
Theorem report_7 : Decision 4 2 4 raw7 rank7 ending7 reasons7.
Proof. exact (certify 4 2 4 raw7 rank7 ending7 reasons7 eq_refl eq_refl eq_refl). Qed.
Definition wanted7 (i : nat) : bool := nth i [true;true;true;false] false.
Theorem objection_7 : ~Ends 4 2 4 raw7 rank7 wanted7.
Proof. exact (wrong_list 4 2 4 raw7 rank7 ending7 reasons7 report_7 wanted7 3 ltac:(lia) ltac:(discriminate)). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[false;false];[false;true]] []) false.
Definition rank8 (i : nat) : nat := nth i [0;1] 0.
Definition ending8 (i : nat) : bool := nth i [true;false] false.
Definition reasons8 (i : nat) : nat := nth i [1;0] 0.
Theorem report_8 : Decision 2 1 2 raw8 rank8 ending8 reasons8.
Proof. exact (certify 2 1 2 raw8 rank8 ending8 reasons8 eq_refl eq_refl eq_refl). Qed.
Definition wanted8 (i : nat) : bool := nth i [true;true] false.
Theorem objection_8 : ~Ends 2 1 2 raw8 rank8 wanted8.
Proof. exact (wrong_list 2 1 2 raw8 rank8 ending8 reasons8 report_8 wanted8 1 ltac:(lia) ltac:(discriminate)). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [] []) false.
Definition rank9 (i : nat) : nat := nth i [] 0.
Definition ending9 (i : nat) : bool := nth i [] false.
Definition reasons9 (i : nat) : nat := nth i [] 0.
Theorem report_9 : Decision 0 0 0 raw9 rank9 ending9 reasons9.
Proof. exact (certify 0 0 0 raw9 rank9 ending9 reasons9 eq_refl eq_refl eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [[];[]] []) false.
Definition rank10 (i : nat) : nat := nth i [0;1] 0.
Definition ending10 (i : nat) : bool := nth i [false;true] false.
Definition reasons10 (i : nat) : nat := nth i [0;0] 0.
Theorem report_10 : Decision 0 2 2 raw10 rank10 ending10 reasons10.
Proof. exact (certify 0 2 2 raw10 rank10 ending10 reasons10 eq_refl eq_refl eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [[true;true];[false;false]] []) false.
Definition rank11 (i : nat) : nat := nth i [1;0] 0.
Definition ending11 (i : nat) : bool := nth i [true;false] false.
Definition reasons11 (i : nat) : nat := nth i [0;0] 0.
Theorem report_11 : Decision 2 0 2 raw11 rank11 ending11 reasons11.
Proof. exact (certify 2 0 2 raw11 rank11 ending11 reasons11 eq_refl eq_refl eq_refl). Qed.

Definition raw12 (i x : nat) : bool := nth x (nth i [[true;false];[false;true]] []) false.
Definition rank12 (i : nat) : nat := nth i [0;1] 0.
Definition ending12 (i : nat) : bool := nth i [true;true] false.
Definition reasons12 (i : nat) : nat := nth i [0;0] 0.
Theorem report_12 : Decision 2 5 2 raw12 rank12 ending12 reasons12.
Proof. exact (certify 2 5 2 raw12 rank12 ending12 reasons12 eq_refl eq_refl eq_refl). Qed.

Definition raw13 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false];[false;true;false;false;false];[false;false;true;false;false];[false;false;false;true;false];[false;false;false;false;true]] []) false.
Definition rank13 (i : nat) : nat := nth i [0;1;2;3;4] 0.
Definition ending13 (i : nat) : bool := nth i [false;false;true;true;true] false.
Definition reasons13 (i : nat) : nat := nth i [0;0;9;8;5] 0.
Theorem report_13 : Decision 5 2 5 raw13 rank13 ending13 reasons13.
Proof. exact (certify 5 2 5 raw13 rank13 ending13 reasons13 eq_refl eq_refl eq_refl). Qed.
