From Stdlib Require Import Arith Lia Bool List.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback.

Definition requestList (v:History) (f:Row->nat) : Row := map f v.
Definition receiptCounts : Row := [4;4;4;4;6;6].
Definition audited (r:Row) := if list_eq_dec Nat.eq_dec r receiptCounts then true else false.
Definition oldCounts : Row := [2;2;0;0;0;0;2;2].
Definition twelveCode := 4.
Definition otherCode := 5.
Definition validQuestion (q:Row) := forallb (fun a=>andb (1<=?a) (a<=?7)) q.
Definition sameList (r s:Row) := r=s.

Definition Splits : Row -> nat -> bool :=
fun r a => Separates r (oneLine a)
.

Definition OneCode : Row -> nat :=
fun r => choose (andB (Splits r one) (notB (Splits r four))) one
  (choose (andB (Splits r two) (notB (Splits r one))) two three)
.

Definition Route : Row -> nat :=
fun r => choose (lessB (total r) two) zero
  (choose (sameN (total r) two) (OneCode r)
     (choose (Separates r (askTwo one two)) twelveCode otherCode))
.

Definition Panel : nat -> Row :=
fun t => chooseRow (sameN t zero) noneR
  (chooseRow (sameN t one) (oneLine one)
   (chooseRow (sameN t two) (oneLine two)
    (chooseRow (sameN t three) (oneLine four)
     (chooseRow (sameN t twelveCode) (askTwo one two) (askTwo four seven)))))
.

Definition Pick : Row -> Row :=
fun r => Panel (Route r)
.

Definition OldThree : Row -> bool :=
fun r => andB (sameN (total r) two)
   (andB (notB (Splits r one)) (andB (notB (Splits r two)) (Splits r three)))
.

Definition Groups : nat -> History :=
fun i => profiles Origins (surround (Protected i) two)
.

Definition Seen : nat -> Row :=
fun i => mapN (hits (requestList (Groups i) Route)) (indices six)
.

Definition OldHits : nat -> nat :=
fun i => nrows (Groups i) OldThree
.

Definition CheckOne : Row -> bool :=
fun r => andB (lessB (Route r) six)
   (andB (validQuestion (Pick r)) (andB (Separates r (Pick r))
      (sameN (total (Pick r)) (minus (total r) one))))
.

Definition Day : nat -> bool :=
fun i => andB (audited (Seen i)) (everyRow (Groups i) CheckOne)
.

Definition NeedsPair : nat -> nat -> bool :=
fun a b => listed Panels (fun r => andB (sameN (total r) two)
   (andB (notB (Splits r a)) (notB (Splits r b))))
.

Definition NeedsTwo : nat -> nat -> bool :=
fun a b => listed Panels (fun r => andB (sameN (total r) three)
   (notB (Separates r (askTwo a b))))
.

Definition ScheduleLaw : Prop :=
eqB (belowAll eight Day) lit
.

Definition ExposureLaw : Prop :=
sameList (mapN OldHits Universe) oldCounts
.

Definition BalanceLaw : Prop :=
allN (fun i =>
  implies (ltN i eight) (sameList (Seen i) receiptCounts))
.

Definition QuestionLaw : Prop :=
allN (fun i => allWords (fun z =>
  implies (OnHold z i) (both (Legal (Pick (Origins z)))
    (both (CanAsk (Origins z) (Pick (Origins z)))
      (eqN (total (Pick (Origins z))) (minus (total (Origins z)) one))))))
.

Definition MenusLaw : Prop :=
eqB (each lines (fun a => each lines (fun d => andB (NeedsPair a d) (NeedsTwo a d)))) lit
.

Definition NoExclusionLaw : Prop :=
allN (fun i => allN (fun j =>
  implies (ltN i eight) (implies (ltN j six)
    (someWord (fun z => both (OnHold z i) (eqN (Route (Origins z)) j))))))
.

Theorem schedule_law : ScheduleLaw.
Proof. reflexivity. Qed.

Theorem exposure_law : ExposureLaw.
Proof. reflexivity. Qed.

Lemma day_ok i (p:i<8) : audited (Seen i)=true /\ everyRow (Groups i) CheckOne=true.
Proof. exact (proj1 (andb_true_iff _ _) (FiveFaces.first_aux 8 Day schedule_law i p)). Qed.

Theorem balance_law : BalanceLaw.
Proof.
  intros i p. pose proof (proj1 (day_ok i p)) as q. unfold audited in q.
  destruct (list_eq_dec _ _ _);[assumption|discriminate].
Qed.

Theorem question_law : QuestionLaw.
Proof.
  intros i z h.
  pose proof (proj2 (proj1 (meaning_law z i) h)) as g.
  change (In i (filter (fun j=>mismatch (Protected j) z=?2) Universe)) in g.
  apply filter_In in g. destruct g as [_ e]. apply Nat.eqb_eq in e.
  assert (len:length (Protected i)=8) by (unfold Protected,Plain,readQ;rewrite length_map;reflexivity).
  assert (k:In z (surround (Protected i) 2)) by
    exact (proj2 (layer_law _ _ _) (conj (eq_trans (proj1 (proj2 h)) (eq_sym len)) e)).
  assert (a:In (Origins z) (Groups i)) by (apply in_map;exact k).
  pose proof (proj1 (forallb_forall _ _) (proj2 (day_ok i (proj1 h))) _ a) as q.
  unfold CheckOne,andB in q. rewrite !andb_true_iff in q.
  destruct q as [_ [p [s t]]]. split.
  - intros j v. pose proof (proj1 (forallb_forall _ _) p _ v) as b.
    rewrite andb_true_iff,!Nat.leb_le in b. exact b.
  - split;[exact (proj1 (decision_law _ _) s)|apply Nat.eqb_eq in t;exact t].
Qed.

Theorem menus_law : MenusLaw.
Proof. reflexivity. Qed.

Theorem no_exclusion_law : NoExclusionLaw.
Proof.
  intros i j p q.
  pose proof (balance_law i p) as e.
  assert (v:0<label receiptCounts j).
  { assert (w:belowAll 6 (fun k=>lessB 0 (label receiptCounts k))=true) by reflexivity.
    exact (proj1 (Nat.ltb_lt _ _) (FiveFaces.first_aux _ _ w j q)). }
  unfold sameList in e. rewrite <-e in v.
  assert (a:0<hits (requestList (Groups i) Route) j).
  { unfold label,Seen,mapN,indices,six in v.
    assert (b:j<6) by exact q.
    rewrite (nth_indep _ 0 (hits (requestList (Groups i) Route) 0)) in v by (rewrite length_map,length_seq;lia).
    rewrite map_nth,seq_nth in v by lia. exact v. }
  assert (occ:In j (requestList (Groups i) Route)) by exact (proj2 (count_occ_In Nat.eq_dec _ _) a).
  clear a. rename occ into a.
  unfold requestList in a. apply in_map_iff in a. destruct a as [r [g mem]].
  unfold Groups,profiles in mem. apply in_map_iff in mem. destruct mem as [z [<- h]].
  destruct (proj1 (layer_law _ _ _) h) as [len d].
  assert (w:length (Protected i)=8) by (unfold Protected,Plain,readQ;rewrite length_map;reflexivity).
  exists z. split;[|exact g]. split;[exact p|]. split;[exact (eq_trans len w)|].
  split;[unfold leN;unfold eqN in d;lia|].
  exact (all_doubles_law _ _ _ _ (proj1 concrete_law) (proj1 (proj2 concrete_law)) p h).
Qed.
