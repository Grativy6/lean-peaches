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
Definition frozen0 (i : nat) : bool := nth i [true;true;false;false] false.
Definition bad0 (i : nat) : bool := nth i [false;false;false;true] false.
Definition missing0 (i : nat) : bool := nth i [false;false;true;true] false.
Definition locked0 (i : nat) : bool := nth i [false;false;false;false] false.
Theorem sheet_0 : RecordClaim 4 4 raw0 frozen0 1 1 0 2 3 1 2 false bad0 missing0 locked0.
Proof. exact (diagnose 4 4 raw0 frozen0 1 1 0 2 3 1 2 false bad0 missing0 locked0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem status_0 : Price 4 4 raw0 frozen0 1 1 1 2.
Proof. exact (price 4 4 raw0 frozen0 1 1 1 2 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Definition target0 (i : nat) : nat := nth i [1;1;2;3;4] 0.
Theorem plan_0 : Plan 4 4 raw0 frozen0 1 1 1 1 target0.
Proof. exact (verifyPlan 4 4 raw0 frozen0 1 1 1 1 target0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
