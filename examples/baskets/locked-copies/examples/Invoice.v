From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime SlotRepair.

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

Definition equalBits n (s t:Mark) := allTests n (fun i => Bool.eqb (s i) (t i)).

Lemma bits n s t (h:equalBits n s t=true) : forall i,i<n -> s i=t i.
Proof. intros i l. apply Bool.eqb_true_iff. exact (proj1 (allTests_iff _ _) h i l). Qed.

Definition RecordClaim k n w l p a code free gaps b m blocked (bad absent veto:Mark) :=
  (forall i,i<n -> bad i=Wrong w i) /\
  (forall x,x<k -> absent x=Skip n w AllSlots x) /\
  (forall i,i<n -> veto i=(l i && Wrong w i)) /\
  Free n l=free /\ Gaps k n w l=gaps /\ Bad n w=b /\ Missing k n w=m /\
  Blocked n w l=blocked /\ Score k n w l p a=code /\
  (Allows k n w l p a <-> code=0) /\
  (forall i j,Allows k n w l i j <-> blocked=false /\ gaps<=free+j /\ b<=i /\ m<=i+j).

Theorem diagnose k n w l p a code free gaps b m blocked bad absent veto
    (d:equalBits n bad (Wrong w)=true)
    (e:equalBits k absent (Skip n w AllSlots)=true)
    (f:equalBits n veto (fun i => l i && Wrong w i)=true)
    (r:Free n l=free) (s:Gaps k n w l=gaps)
    (g:Bad n w=b) (z:Missing k n w=m)
    (h:Blocked n w l=blocked) (c:Score k n w l p a=code) :
    RecordClaim k n w l p a code free gaps b m blocked bad absent veto.
Proof.
  split;[apply bits;exact d|]. split;[apply bits;exact e|]. split;[apply bits;exact f|].
  split;[exact r|]. split;[exact s|]. split;[exact g|]. split;[exact z|].
  split;[exact h|]. split;[exact c|]. split.
  - rewrite <-c. symmetry. apply score_law.
  - intros i j. rewrite <-h,<-r,<-s,<-g,<-z.
    assert (pass:Blocked n w l=false <-> Safe n w l) by apply block_law.
    rewrite pass. exact (budget_law _ _ _ _ _ _).
Qed.

Definition Price k n w l b floor top total :=
  (forall c,WholePrice k n w l c <-> total<=c) /\
  (forall i j,Best k n w l i j <-> floor<=j /\ j<=top /\ total=i+j) /\
  Bad n w=b /\ MinAdd k n w l=floor /\ top=total-b /\ MinTouch k n w=total.

Theorem price k n w l b floor top total
    (safe:Blocked n w l=false) (x:Bad n w=b) (y:MinAdd k n w l=floor)
    (z:top=total-b) (t:MinTouch k n w=total) :
    Price k n w l b floor top total.
Proof.
  pose proof (proj1 (block_law _ _ _) safe) as pass.
  split.
  - intro c. rewrite <-t, (total_law k n w l c). split;[intros [_ e];exact e|].
    intro e. split;assumption.
  - split.
    + intros i j. rewrite (segment_law k n w l i j).
      assert (low:b<=total) by (rewrite <-x,<-t;apply Nat.le_max_l).
      unfold both,leN,eqN,addN. rewrite x,y,t. split.
      * intros [_ [a [g h]]]. repeat split;lia.
      * intros [a [g h]]. split;[exact pass|]. repeat split;lia.
    + repeat split;assumption.
Qed.

Theorem impossible k n w l (h:Blocked n w l=true) :
    forall i j,~Allows k n w l i j.
Proof.
  intros i j v. pose proof (proj2 (block_law _ _ _) (proj1 (necessary_law _ _ _ _ _ _ v))) as z.
  exact (Bool.diff_true_false (eq_trans (eq_sym h) z)).
Qed.

Definition Plan k n w l p a old added v :=
  Extension k n w l added v /\ size n (Changed w v)=old /\ old<=p /\ added<=a /\
  Best k n w l old added /\ (forall i j,Allows k n w l i j -> j<=a -> old<=i).

Theorem verifyPlan k n w l p a old added v
    (pin:allTests n (fun i => negb (l i) || sameN (w i) (v i))=true)
    (good:Blocked (n+added) v AllSlots=false)
    (all:allTests k (fun x => negb (Skip (n+added) v AllSlots x))=true)
    (cost:size n (Changed w v)=old)
    (fit:below p old=false) (space:below a added=false)
    (sum:old+added=MinTouch k n w) (least:MinOld k n w a=old) :
    Plan k n w l p a old added v.
Proof.
  assert (done:Extension k n w l added v).
  { split.
    - intros i g x. pose proof (proj1 (allTests_iff _ _) pin i g) as y.
      cbv beta zeta in y. rewrite x in y. apply Nat.eqb_eq. exact y.
    - split;[apply block_law;exact good|].
      intros x g. assert (y:Skip (n+added) v AllSlots x=false)
        by (apply Bool.negb_true_iff;exact (proj1 (allTests_iff _ _) all x g)).
      destruct (proj1 (missing_law _ _ _ _) y) as [i [z [_ r]]]. exists i. split;assumption. }
  assert (ok:Allows k n w l old added).
  { exists added. split;[apply Nat.le_refl|]. exists v. split;[exact done|unfold leN;lia]. }
  destruct (proj1 (frontier_law _ _ _ _ _ _) ok) as [s [c [b _]]].
  split;[exact done|]. split;[exact cost|]. split;[apply Nat.ltb_ge;exact fit|].
  split;[apply Nat.ltb_ge;exact space|]. split.
  - apply segment_law. split;[exact s|]. split;[exact c|]. split;[exact b|exact sum].
  - intros i j h le. pose proof (proj2 (proj2 (proj1 (old_law _ _ _ _ _ _) h))) as r.
    unfold leN,MinOld,larger,minus in r. unfold MinOld,larger,minus in least. lia.
Qed.

Definition raw0 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen0 (i : nat) : bool := nth i [true;false;false;false] false.
Definition bad0 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing0 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked0 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_0 : RecordClaim 4 4 raw0 frozen0 2 0 0 3 3 1 2 false bad0 missing0 locked0.
Proof. exact (diagnose 4 4 raw0 frozen0 2 0 0 3 3 1 2 false bad0 missing0 locked0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_0 : Price 4 4 raw0 frozen0 1 0 1 2.
Proof. exact (price 4 4 raw0 frozen0 1 0 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target0 (i : nat) : nat := nth i [1;4;2;3] 0.
Theorem plan_0 : Plan 4 4 raw0 frozen0 2 0 2 0 target0.
Proof. exact (verifyPlan 4 4 raw0 frozen0 2 0 2 0 target0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw1 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen1 (i : nat) : bool := nth i [true;true;false;false] false.
Definition bad1 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing1 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked1 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_1 : RecordClaim 4 4 raw1 frozen1 1 1 0 2 3 1 2 false bad1 missing1 locked1.
Proof. exact (diagnose 4 4 raw1 frozen1 1 1 0 2 3 1 2 false bad1 missing1 locked1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_1 : Price 4 4 raw1 frozen1 1 1 1 2.
Proof. exact (price 4 4 raw1 frozen1 1 1 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target1 (i : nat) : nat := nth i [1;1;2;3;4] 0.
Theorem plan_1 : Plan 4 4 raw1 frozen1 1 1 1 1 target1.
Proof. exact (verifyPlan 4 4 raw1 frozen1 1 1 1 1 target1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw2 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen2 (i : nat) : bool := nth i [false;false;false;true] false.
Definition bad2 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing2 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked2 (i : nat) : bool := nth i [false;false;false;true] false.
Theorem sheet_2 : RecordClaim 4 4 raw2 frozen2 1 1 1 3 4 1 2 true bad2 missing2 locked2.
Proof. exact (diagnose 4 4 raw2 frozen2 1 1 1 3 4 1 2 true bad2 missing2 locked2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_2 : forall i j, ~Allows 4 4 raw2 frozen2 i j.
Proof. exact (impossible 4 4 raw2 frozen2 eq_refl). Qed.

Definition raw3 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen3 (i : nat) : bool := nth i [true;true;false;false] false.
Definition bad3 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing3 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked3 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_3 : RecordClaim 4 4 raw3 frozen3 2 0 2 2 3 1 2 false bad3 missing3 locked3.
Proof. exact (diagnose 4 4 raw3 frozen3 2 0 2 2 3 1 2 false bad3 missing3 locked3 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_3 : Price 4 4 raw3 frozen3 1 1 1 2.
Proof. exact (price 4 4 raw3 frozen3 1 1 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw4 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen4 (i : nat) : bool := nth i [false;false;false;false] false.
Definition bad4 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing4 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked4 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_4 : RecordClaim 4 4 raw4 frozen4 0 2 4 4 4 1 2 false bad4 missing4 locked4.
Proof. exact (diagnose 4 4 raw4 frozen4 0 2 4 4 4 1 2 false bad4 missing4 locked4 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_4 : Price 4 4 raw4 frozen4 1 0 1 2.
Proof. exact (price 4 4 raw4 frozen4 1 0 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw5 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen5 (i : nat) : bool := nth i [false;false;false;false] false.
Definition bad5 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing5 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked5 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_5 : RecordClaim 4 4 raw5 frozen5 1 0 8 4 4 1 2 false bad5 missing5 locked5.
Proof. exact (diagnose 4 4 raw5 frozen5 1 0 8 4 4 1 2 false bad5 missing5 locked5 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_5 : Price 4 4 raw5 frozen5 1 0 1 2.
Proof. exact (price 4 4 raw5 frozen5 1 0 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw6 (i : nat) : nat := nth i [1;1;2;0] 0.
Definition frozen6 (i : nat) : bool := nth i [false;false;false;false] false.
Definition bad6 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing6 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked6 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_6 : RecordClaim 4 4 raw6 frozen6 2 1 0 4 4 1 2 false bad6 missing6 locked6.
Proof. exact (diagnose 4 4 raw6 frozen6 2 1 0 4 4 1 2 false bad6 missing6 locked6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_6 : Price 4 4 raw6 frozen6 1 0 1 2.
Proof. exact (price 4 4 raw6 frozen6 1 0 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target6 (i : nat) : nat := nth i [1;1;2;3;4] 0.
Theorem plan_6 : Plan 4 4 raw6 frozen6 2 1 1 1 target6.
Proof. exact (verifyPlan 4 4 raw6 frozen6 2 1 1 1 target6 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw7 (i : nat) : nat := nth i [] 0.
Definition frozen7 (i : nat) : bool := nth i [] false.
Definition bad7 (i : nat) : bool := nth i [] false.
Definition missing7 (i : nat) : bool := nth i [] false.
Definition locked7 (i : nat) : bool := nth i [] false.
Theorem sheet_7 : RecordClaim 0 0 raw7 frozen7 0 0 0 0 0 0 0 false bad7 missing7 locked7.
Proof. exact (diagnose 0 0 raw7 frozen7 0 0 0 0 0 0 0 false bad7 missing7 locked7 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_7 : Price 0 0 raw7 frozen7 0 0 0 0.
Proof. exact (price 0 0 raw7 frozen7 0 0 0 0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target7 (i : nat) : nat := nth i [] 0.
Theorem plan_7 : Plan 0 0 raw7 frozen7 0 0 0 0 target7.
Proof. exact (verifyPlan 0 0 raw7 frozen7 0 0 0 0 target7 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw8 (i : nat) : nat := nth i [] 0.
Definition frozen8 (i : nat) : bool := nth i [] false.
Definition bad8 (i : nat) : bool := nth i [] false.
Definition missing8 (i : nat) : bool := nth i [true;true;true] false.
Definition locked8 (i : nat) : bool := nth i [] false.
Theorem sheet_8 : RecordClaim 3 0 raw8 frozen8 0 3 0 0 3 0 3 false bad8 missing8 locked8.
Proof. exact (diagnose 3 0 raw8 frozen8 0 3 0 0 3 0 3 false bad8 missing8 locked8 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_8 : Price 3 0 raw8 frozen8 0 3 3 3.
Proof. exact (price 3 0 raw8 frozen8 0 3 3 3 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target8 (i : nat) : nat := nth i [1;2;3] 0.
Theorem plan_8 : Plan 3 0 raw8 frozen8 0 3 0 3 target8.
Proof. exact (verifyPlan 3 0 raw8 frozen8 0 3 0 3 target8 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw9 (i : nat) : nat := nth i [0;0;0] 0.
Definition frozen9 (i : nat) : bool := nth i [false;false;false] false.
Definition bad9 (i : nat) : bool := nth i [true;true;true] false.
Definition missing9 (i : nat) : bool := nth i [true] false.
Definition locked9 (i : nat) : bool := nth i [false;false;false] false.
Theorem sheet_9 : RecordClaim 1 3 raw9 frozen9 3 0 0 3 1 3 1 false bad9 missing9 locked9.
Proof. exact (diagnose 1 3 raw9 frozen9 3 0 0 3 1 3 1 false bad9 missing9 locked9 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_9 : Price 1 3 raw9 frozen9 3 0 0 3.
Proof. exact (price 1 3 raw9 frozen9 3 0 0 3 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target9 (i : nat) : nat := nth i [1;2;2] 0.
Theorem plan_9 : Plan 1 3 raw9 frozen9 3 0 3 0 target9.
Proof. exact (verifyPlan 1 3 raw9 frozen9 3 0 3 0 target9 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw10 (i : nat) : nat := nth i [1;2] 0.
Definition frozen10 (i : nat) : bool := nth i [true;true] false.
Definition bad10 (i : nat) : bool := nth i [false;false] false.
Definition missing10 (i : nat) : bool := nth i [false;false] false.
Definition locked10 (i : nat) : bool := nth i [false;false] false.
Theorem sheet_10 : RecordClaim 2 2 raw10 frozen10 0 0 0 0 0 0 0 false bad10 missing10 locked10.
Proof. exact (diagnose 2 2 raw10 frozen10 0 0 0 0 0 0 0 false bad10 missing10 locked10 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_10 : Price 2 2 raw10 frozen10 0 0 0 0.
Proof. exact (price 2 2 raw10 frozen10 0 0 0 0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target10 (i : nat) : nat := nth i [1;2] 0.
Theorem plan_10 : Plan 2 2 raw10 frozen10 0 0 0 0 target10.
Proof. exact (verifyPlan 2 2 raw10 frozen10 0 0 0 0 target10 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw11 (i : nat) : nat := nth i [0] 0.
Definition frozen11 (i : nat) : bool := nth i [true] false.
Definition bad11 (i : nat) : bool := nth i [true] false.
Definition missing11 (i : nat) : bool := nth i [] false.
Definition locked11 (i : nat) : bool := nth i [true] false.
Theorem sheet_11 : RecordClaim 0 1 raw11 frozen11 0 0 5 0 0 1 0 true bad11 missing11 locked11.
Proof. exact (diagnose 0 1 raw11 frozen11 0 0 5 0 0 1 0 true bad11 missing11 locked11 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_11 : forall i j, ~Allows 0 1 raw11 frozen11 i j.
Proof. exact (impossible 0 1 raw11 frozen11 eq_refl). Qed.

Definition raw12 (i : nat) : nat := nth i [1;2;3;4;4;6;2;7] 0.
Definition frozen12 (i : nat) : bool := nth i [false;false;false;false;false;false;false;false] false.
Definition bad12 (i : nat) : bool := nth i [false;false;false;false;false;false;false;false] false.
Definition missing12 (i : nat) : bool := nth i [false;false;false;false;true;false] false.
Definition locked12 (i : nat) : bool := nth i [false;false;false;false;false;false;false;false] false.
Theorem sheet_12 : RecordClaim 6 8 raw12 frozen12 1 0 0 8 6 0 1 false bad12 missing12 locked12.
Proof. exact (diagnose 6 8 raw12 frozen12 1 0 0 8 6 0 1 false bad12 missing12 locked12 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_12 : Price 6 8 raw12 frozen12 0 0 1 1.
Proof. exact (price 6 8 raw12 frozen12 0 0 1 1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target12 (i : nat) : nat := nth i [1;2;3;4;5;6;2;7] 0.
Theorem plan_12 : Plan 6 8 raw12 frozen12 1 0 1 0 target12.
Proof. exact (verifyPlan 6 8 raw12 frozen12 1 0 1 0 target12 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw13 (i : nat) : nat := nth i [0;0;4;4] 0.
Definition frozen13 (i : nat) : bool := nth i [true;true;true;true] false.
Definition bad13 (i : nat) : bool := nth i [true;true;false;false] false.
Definition missing13 (i : nat) : bool := nth i [true;true;true] false.
Definition locked13 (i : nat) : bool := nth i [true;true;false;false] false.
Theorem sheet_13 : RecordClaim 3 4 raw13 frozen13 1 2 7 0 3 2 3 true bad13 missing13 locked13.
Proof. exact (diagnose 3 4 raw13 frozen13 1 2 7 0 3 2 3 true bad13 missing13 locked13 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_13 : forall i j, ~Allows 3 4 raw13 frozen13 i j.
Proof. exact (impossible 3 4 raw13 frozen13 eq_refl). Qed.
