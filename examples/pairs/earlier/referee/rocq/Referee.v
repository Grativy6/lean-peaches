From Stdlib Require Import Arith Bool List.
Require Import Ballots Thumb Causes Reports Price Disclose Together.
Definition allN (p:nat->Prop) := forall n,p n.
Definition allB (p:bool->Prop) := forall b,p b.
Definition allV (p:Board->Prop) := forall v,p v.
Definition allT (p:Tags->Prop) := forall z,p z.
Definition allH (p:History->Prop) := forall h,p h.
Definition implies (a b:Prop) := a->b.
Definition both (a b:Prop) := a /\ b.
Definition either (a b:Prop) := a \/ b.
Definition iffP (a b:Prop) := a<->b.
Definition deny (p:Prop) := ~p.
Definition ltN (a b:nat) := a<b.
Definition leN (a b:nat) := a<=b.
Definition eqN (a b:nat) := a=b.
Definition eqB (a b:bool) := a=b.
Definition add := Nat.add.
Definition sub := Nat.sub.
Definition twice (a:nat) := 2*a.
Definition possible := Ballots.Possible.
Definition splitVote := Ballots.Ambiguous.
Definition seats := Ballots.panel.
Definition onTime := Ballots.Fits.
Definition fits := Thumb.Fits.
Definition whenMissing w := exists g, AtDeadline (slice 5 w) 2 1 g.
Definition solve n k s m := exists f, Correct (size n) k s m f.
Definition sliced n w k s m := exists f, Correct (slice n w) k s m f.
Definition bad b := votes (negb b).
Definition anyTags b k s m v := exists z,allowed (blanks v) k s m z /\ truth k z v b.
Definition aligned (z:Tags) v := length z=blanks v.
Definition live k z v := exists b,truth k z v b.
Definition originals k s h := exists b,Ballots.Valid b k s h.
Definition history := Ballots.Valid.
Definition oldBit := Ballots.decisive.
Definition oldMajority h := majority (erase h).
Definition minSignal w k s m := low w s m<=high w k.
Definition built e d w k s m a :=
 works e d w k s m a (encode e d w k) (decode e d w k).

Definition ChairLaw : Prop :=
both (possible true 2 0 (seats 2 1 1))
    (both (deny (possible false 2 0 (seats 2 1 1)))
    (splitVote 2 0 (seats 2 2 0)))
.
Definition BlankLaw : Prop :=
allN (fun w =>
  implies (leN w 3)
  (iffP (whenMissing w) (deny (eqN w 1))))
.
Definition ThumbLaw : Prop :=
allN (fun n => allN (fun k => allN (fun s => allN (fun m =>
  iffP (solve n k s m) (ltN (add (add (twice k) s) m) n)))))
.
Definition SliceLaw : Prop :=
allN (fun n => allN (fun w => allN (fun k => allN (fun s => allN (fun m =>
  implies (leN w n)
  (iffP (sliced n w k s m) (ltN (twice k) (add (sub n w) (twice (sub w (add s m)))))))))))
.
Definition FirstLaw : Prop :=
allB (fun b => allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (fits b k s m v) (possible b k (add s m) v))))))
.
Definition SecondLaw : Prop :=
allB (fun b => allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (fits b k s m v) (onTime b k (add s m) v))))))
.
Definition EarlierLaw : Prop :=
allN (fun k => allN (fun s => allH (fun h =>
  implies (originals k s h)
  (allB (fun b =>
  iffP (history b k s h) (either (eqB (oldBit k h) false) (eqB (oldMajority h) b)))))))
.
Definition TaggedLaw : Prop :=
allN (fun k => allT (fun z => allV (fun v => allB (fun b =>
  implies (aligned z v)
  (iffP (truth k z v b) (leN (add (bad b v) (spent z)) k))))))
.
Definition EraseLaw : Prop :=
allB (fun b => allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (anyTags b k s m v) (fits b k s m v))))))
.
Definition BoundLaw : Prop :=
allN (fun w => allN (fun k => allN (fun s => allN (fun m => allT (fun z =>
  implies (allowed w k s m z)
  (both (leN (low w s m) (spent z))
    (leN (spent z) (high w k))))))))
.
Definition PrepareLaw : Prop :=
allN (fun w => allN (fun k => allN (fun s => allN (fun m => allN (fun r =>
  implies (leN (low w s m) r)
  (implies (leN r (high w k))
  (both (allowed w k s m (prepared w s m r))
    (eqN (spent (prepared w s m r)) r))))))))
.
Definition BitLaw : Prop :=
allN (fun k => allV (fun v => allT (fun z =>
  implies (aligned z v)
  (implies (live k z v)
  (allB (fun b =>
  iffP (truth k z v b) (either (eqB (knows k z v) false) (eqB (majority v) b))))))))
.
Definition CollapseLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allT (fun z => allV (fun v => allB (fun b =>
  implies (allowed w k s m z)
  (implies (visible d w v)
  (implies (needed e k z v)
  (iffP (truth k z v b) (leN (bad b v) (signal e d k (spent z)))))))))))))))
.
Definition UpperLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allN (fun a =>
  implies (leN (price e d w k s m) a)
  (built e d w k s m a))))))))
.
Definition PriceLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allN (fun a =>
  iffP (can e d w k s m a) (leN (price e d w k s m) a))))))))
.
Definition AgreementLaw : Prop :=
allB (fun e => allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m => allT (fun x => allT (fun z =>
  implies (allowed w k s m x)
  (implies (allowed w k s m z)
  (iffP (agree e d w k x z) (together e d (level d k (spent x)) (level d k (spent z)))))))))))))
.
Definition SmallLaw : Prop :=
allN (fun d => allN (fun w => allN (fun k => allN (fun s => allN (fun m =>
  implies (ltN (add d w) 5)
  (can false d w k s m 2))))))
.
Definition SampleLaw : Prop :=
both (eqN (price false 3 2 3 1 1) 3)
    (eqN (price true 3 2 3 1 1) 3)
.
Definition CostLaw : Prop :=
allN (fun r =>
  eqN (price false (twice r) r (twice r) r 0) (add r 1))
.
Definition DisclosureLaw : Prop :=
allN (fun r =>
  leaks r)
.
Definition ContradictionLaw : Prop :=
allN (fun r =>
  both (eqN (price false (twice r) r r r 0) 1)
    (eqN (price true (twice r) r r r 0) (add r 1)))
.
Definition SameLaw : Prop :=
allN (fun k => allT (fun z => allV (fun v =>
  implies (aligned z v)
  (iffP (common k z v) (both (truth k z v true)
    (both (truth k z v false)
    (leN (add (add (replies v) (masks z)) (twice (spent z))) (twice k))))))))
.
Definition RestoreLaw : Prop :=
allN (fun k => allN (fun s => allN (fun m => allV (fun v =>
  iffP (sameWorld k s m v) (both (fits true k s m v)
    (both (fits false k s m v)
    (leN (add (add (replies v) (sub (blanks v) s)) (low (blanks v) s m)) (twice k))))))))
.

Theorem chair_law : ChairLaw.
Proof. exact Ballots.refusal_breaks_tie. Qed.
Theorem blank_law : BlankLaw.
Proof. exact Thumb.one_blank_is_hardest. Qed.
Theorem thumb_law : ThumbLaw.
Proof. exact Thumb.thumb_iff. Qed.
Theorem slice_law : SliceLaw.
Proof. exact Thumb.slice_iff. Qed.
Theorem first_law : FirstLaw.
Proof. exact Thumb.council_iff. Qed.
Theorem second_law : SecondLaw.
Proof. exact Thumb.deadline_iff. Qed.
Theorem earlier_law : EarlierLaw.
Proof. exact Ballots.one_bit_iff. Qed.
Theorem tagged_law : TaggedLaw.
Proof. exact Causes.truth_iff. Qed.
Theorem erase_law : EraseLaw.
Proof. exact Causes.erase_causes. Qed.
Theorem bound_law : BoundLaw.
Proof. exact Causes.limits. Qed.
Theorem prepare_law : PrepareLaw.
Proof. exact Causes.prepare. Qed.
Theorem bit_law : BitLaw.
Proof. exact Price.one_bit. Qed.
Theorem collapse_law : CollapseLaw.
Proof. exact Reports.collapse. Qed.
Theorem upper_law : UpperLaw.
Proof. exact Reports.upper. Qed.
Theorem price_law : PriceLaw.
Proof. exact Price.price_iff. Qed.
Theorem agreement_law : AgreementLaw.
Proof. exact Disclose.agree_iff. Qed.
Theorem small_law : SmallLaw.
Proof. exact Price.smallest. Qed.
Theorem sample_law : SampleLaw.
Proof. exact Disclose.sample. Qed.
Theorem cost_law : CostLaw.
Proof. exact Disclose.without_votes. Qed.
Theorem disclosure_law : DisclosureLaw.
Proof. exact Disclose.disclosure. Qed.
Theorem contradiction_law : ContradictionLaw.
Proof. exact Disclose.contradiction. Qed.
Theorem same_law : SameLaw.
Proof. exact Together.common_iff. Qed.
Theorem restore_law : RestoreLaw.
Proof. exact Together.paid. Qed.
