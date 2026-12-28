From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet.

Definition seven := 7.
Definition nine := 9.
Definition upTo (n:nat) (p:nat->bool) := forallb p (seq 0 (S n)).
Fixpoint ladder (k:nat) : Row := match k with 0=>[] | S n => S n::ladder n end.
Fixpoint visible (a p:nat) (r:Row) : bool := match r with
  | []=>true
  | z::s=> if a=?S (length s) then z=?p else visible a p s end.
Fixpoint free (a b k x:nat) : bool := match k with
  | 0=>x=?0
  | S n=> if (a=?S n) || (b=?S n) then free a b n x
          else free a b n x || ((S n<=?x) && free a b n (x-S n)) end.
Definition listEq (s t:History) := s=t.
Definition singleton (s:Row) : History := [s].

Definition OpenSlot : nat -> nat -> nat -> nat -> Prop :=
fun k a b x => eqB (free a b k x) lit
.

Definition Tick : nat -> nat -> nat :=
fun a p => choose (sameN p zero) zero a
.

Definition Deposit : nat -> nat -> nat -> nat :=
fun k a p => choose (atLeast k a) (Tick a p) zero
.

Definition Paid : nat -> nat -> nat -> nat -> nat -> nat :=
fun k a b p q => addN (Deposit k a p) (Deposit k b q)
.

Definition Mark : nat -> nat -> nat -> nat -> Row -> bool :=
fun a b p q s => andB (visible a p s) (visible b q s)
.

Definition RowOK : nat -> nat -> Row -> Prop :=
fun k x s => both (inRoll s (history k)) (eqN (assess (ladder k) s) (addN (triangle k) x))
.

Definition Witness : nat -> nat -> nat -> nat -> nat -> nat -> Row -> Prop :=
fun k a b p q x s => both (RowOK k x s) (eqB (Mark a b p q s) lit)
.

Definition Extends : nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun k a b p q x => someRow (Witness k a b p q x)
.

Definition Remainder : nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun k a b p q x => someN (fun y =>
   both (OpenSlot k a b y) (eqN x (addN (Paid k a b p q) y)))
.

Definition Slot : nat -> nat -> Prop :=
fun k a => both (ltN zero a) (leN a k)
.

Definition Names : nat -> nat -> nat -> Prop :=
fun k a b => both (ltN zero a) (both (ltN a b) (leN b k))
.

Definition OneOpen : nat -> nat -> Prop :=
fun k x => allN (fun a => implies (Slot k a)
   (allN (fun p => implies (leN p one) (Extends k a zero p zero x))))
.

Definition TwoOpen : nat -> nat -> Prop :=
fun k x => allN (fun a => allN (fun b => implies (Names k a b)
  (allN (fun p => allN (fun q => implies (leN p one)
     (implies (leN q one) (Extends k a b p q x)))))))
.

Definition Reserve : nat -> nat :=
fun k => minus (times two k) one
.

Definition SingleRange : nat -> nat -> Prop :=
fun k x => both (leN k x)
  (both (leN x (triangle (minus k one))) (implies (eqN k four) (eqN x five)))
.

Definition DoubleRange : nat -> nat -> Prop :=
fun k x => both (leN (Reserve k) x) (leN x (triangle (minus k two)))
.

Definition SingleTest : nat -> nat -> bool :=
fun k x => andB (atLeast x k)
  (andB (atLeast (triangle (minus k one)) x) (orB (notB (sameN k four)) (sameN x five)))
.

Definition DoubleTest : nat -> nat -> bool :=
fun k x => andB (atLeast x (Reserve k)) (atLeast (triangle (minus k two)) x)
.

Definition Room : nat -> nat -> nat -> nat -> nat -> Prop :=
fun k a b l h => allN (fun y =>
  implies (leN l y) (implies (leN y h) (OpenSlot k a b y)))
.

Definition TestRoom : nat -> nat -> nat -> nat -> nat -> bool :=
fun k a b l h => upTo h (fun y => orB (notB (atLeast y l)) (free a b k y))
.

Definition Solo : nat -> nat -> bool :=
fun k t => andB (atLeast t (triangle k)) (SingleTest k (minus t (triangle k)))
.

Definition Duo : nat -> nat -> bool :=
fun k t => andB (atLeast t (triangle k)) (DoubleTest k (minus t (triangle k)))
.

Definition View42 : nat -> nat -> nat -> nat -> History :=
fun a b p q => whereTrue (Ways capExample one midBill) (Mark a b p q)
.

Definition Spread : nat -> nat -> nat -> nat -> nat :=
fun a b p q => number (View42 a b p q)
.

Definition Rare : Row :=
push zero (push zero (push one (push one (push one (push one (push zero blank))))))
.

Definition RowSweep : nat -> bool :=
fun k => upTo k (fun a => orB (sameN a zero)
   (TestRoom k a zero (minus k a) (triangle (minus k one))))
.

Definition PairSweep : nat -> bool :=
fun k => upTo k (fun b => upTo b (fun a =>
   orB (orB (sameN a zero) (sameN a b))
     (TestRoom k a b (minus (Reserve k) (addN a b)) (triangle (minus k two)))))
.

Definition CellLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun h => allN (fun l =>
  iffP (eqB (TestRoom k a b l h) lit) (Room k a b l h))))))
.

Definition SkipLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (either (eqN a (successor k)) (eqN b (successor k)))
  (iffP (OpenSlot (successor k) a b x) (OpenSlot k a b x))))))
.

Definition FreeLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (neN a (successor k)) (implies (neN b (successor k))
  (iffP (OpenSlot (successor k) a b x)
    (either (OpenSlot k a b x)
      (both (leN (successor k) x) (OpenSlot k a b (minus x (successor k)))))))))))
.

Definition ExcessLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (OpenSlot k a b x) (leN x (triangle k))))))
.

Definition OrdinaryLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (either (eqN a zero) (ltN k a))
   (implies (either (eqN b zero) (ltN k b))
     (iffP (OpenSlot k a b x) (leN x (triangle k))))))))
.

Definition SoloRoomLaw : Prop :=
allN (fun k => allN (fun a =>
  implies (leN five k) (implies (Slot k a) (Room k a zero (minus k a) (triangle (minus k one))))))
.

Definition DuoRoomLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b =>
  implies (leN seven k) (implies (Names k a b) (Room k a b (minus (Reserve k) (addN a b)) (triangle (minus k two)))))))
.

Definition RepliesLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun p => allN (fun q => allN (fun x =>
  implies (neN a b) (implies (leN p one) (implies (leN q one)
    (iffP (Extends k a b p q x) (Remainder k a b p q x))))))))))
.

Definition TestOneLaw : Prop :=
allN (fun k => allN (fun x =>
  iffP (eqB (SingleTest k x) lit) (SingleRange k x)))
.

Definition TestTwoLaw : Prop :=
allN (fun k => allN (fun x =>
  iffP (eqB (DoubleTest k x) lit) (DoubleRange k x)))
.

Definition FourLaw : Prop :=
both (deny (Extends four two zero one zero four)) (deny (Extends four two zero zero zero six))
.

Definition OneLineLaw : Prop :=
allN (fun k => allN (fun x =>
  implies (ltN zero k) (iffP (OneOpen k x) (SingleRange k x))))
.

Definition AnyPairLaw : Prop :=
allN (fun k => allN (fun x =>
  implies (leN two k) (iffP (TwoOpen k x) (DoubleRange k x))))
.

Definition BreakLaw : Prop :=
allN (fun k => allN (fun x =>
  implies (leN two k) (implies (TwoOpen k x) (leN seven k))))
.

Definition BuyerLaw : Prop :=
allN (fun k => allN (fun t =>
  implies (leN two k) (both
   (iffP (eqB (Solo k t) lit) (someN (fun x => both (eqN t (addN (triangle k) x)) (OneOpen k x))))
   (iffP (eqB (Duo k t) lit) (someN (fun x => both (eqN t (addN (triangle k) x)) (TwoOpen k x)))))))
.

Definition AtSevenLaw : Prop :=
allRows (fun s =>
  iffP (RowOK seven (times two seven) s) (inRoll s (Ways capExample one midBill)))
.

Definition FirstPairLaw : Prop :=
TwoOpen seven (times two seven)
.

Definition ScopeLaw : Prop :=
allN (fun a => allN (fun b => allN (fun p => allN (fun q => allRows (fun s =>
  iffP (inRoll s (View42 a b p q)) (Witness seven a b p q (times two seven) s))))))
.

Definition FullExposureLaw : Prop :=
listEq (View42 six seven zero zero) (singleton Rare)
.

Definition BothKnownLaw : Prop :=
allRows (fun s =>
  implies (Witness seven six seven zero zero (times two seven) s) (eqR s Rare))
.

Definition FourPricesLaw : Prop :=
both (eqN (Spread six seven zero zero) one) (both (eqN (Spread six seven one zero) three)
   (both (eqN (Spread six seven zero one) three) (eqN (Spread six seven one one) one)))
.

Definition SweepLaw : Prop :=
both (eqB (RowSweep five) lit) (both (eqB (PairSweep seven) lit) (eqB (PairSweep eight) lit))
.



Lemma first_aux n p : upTo n p=true <-> forall i,i<=n -> p i=true.
Proof.
  unfold upTo. rewrite forallb_forall. split;intros h i k;apply h.
  - apply in_seq. lia.
  - rewrite in_seq in k. lia.
Qed.

Theorem cell_law : CellLaw.
Proof.
  intros k a b h l. unfold TestRoom,Room,allN,implies,eqB,iffP,lit,OpenSlot,leN,orB,notB,atLeast.
  rewrite first_aux. split.
  - intros f y x z. specialize (f y z). apply Nat.leb_le in x. rewrite x in f. exact f.
  - intros f y z. destruct (l<=?y) eqn:x;[apply Nat.leb_le in x;exact (f y x z)|reflexivity].
Qed.

Theorem skip_law : SkipLaw.
Proof.
  intros k a b x h.
  assert (e:((a=?S k)||(b=?S k))=true) by (rewrite orb_true_iff,!Nat.eqb_eq;exact h).
  unfold OpenSlot,successor,iffP. cbn [free]. rewrite e. reflexivity.
Qed.

Theorem free_law : FreeLaw.
Proof.
  intros k a b x h z. unfold neN,successor in h,z. apply Nat.eqb_neq in h,z.
  unfold OpenSlot,successor,iffP,eqB,lit,either,both,leN,minus.
  cbn [free]. rewrite h,z. cbn [orb]. rewrite orb_true_iff,andb_true_iff,Nat.leb_le. reflexivity.
Qed.

Theorem excess_law : ExcessLaw.
Proof.
  intros k a b x. change (OpenSlot k a b x -> x<=triangle k).
  revert x. induction k as [|k ih];intros x h.
  - change ((x=?0)=true) in h. apply Nat.eqb_eq in h. cbn. lia.
  - cbn [triangle].
    destruct (Nat.eq_dec a (S k)) as [u|u].
    + specialize (ih _ (proj1 (skip_law k a b x (or_introl u)) h)). lia.
    + destruct (Nat.eq_dec b (S k)) as [v|v].
      * specialize (ih _ (proj1 (skip_law k a b x (or_intror v)) h)). lia.
      * destruct (proj1 (free_law k a b x u v) h) as [p|[_ p]];
          specialize (ih _ p);unfold minus,successor in ih;lia.
Qed.

Lemma tri_size k : k<=triangle k.
Proof. destruct k;cbn [triangle];lia. Qed.

Lemma span_step k a b l h x (pa:a<>S k) (pb:b<>S k)
    (v:Room k a b l h) (join:S k+l<=h+1) (lo:l<=x) (hi:x<=S k+h) :
    OpenSlot (S k) a b x.
Proof.
  apply (proj2 (free_law k a b x pa pb)).
  destruct (Nat.le_gt_cases x h) as [g|g].
  - left. exact (v _ lo g).
  - right. split;[change (S k<=x);lia|]. apply v;unfold leN,minus,successor;lia.
Qed.

Theorem ordinary_law : OrdinaryLaw.
Proof.
  intros k a b x pa pb. split;[exact (excess_law k a b x)|].
  change (a=0 \/ k<a) in pa. change (b=0 \/ k<b) in pb.
  change (x<=triangle k -> OpenSlot k a b x).
  revert pa pb x. induction k as [|k ih];intros pa pb x h.
  - cbn [triangle] in h. replace x with 0 by lia. reflexivity.
  - cbn [triangle] in h.
    assert (room:Room k a b 0 (triangle k))
      by (intros y _ hy;apply ih;[lia|lia|exact hy]).
    eapply span_step;[lia|lia|exact room|pose proof (tri_size k);lia|lia|exact h].
Qed.

Lemma absent k a b (h:k<b) x : OpenSlot k a b x <-> OpenSlot k a 0 x.
Proof.
  assert (eq:free a b k x=free a 0 k x).
  { revert h x. induction k as [|k ih];intros h x;[reflexivity|].
    cbn [free]. assert (f:(b=?S k)=false) by (apply Nat.eqb_neq;lia).
    rewrite f,!ih by lia. reflexivity. }
  unfold OpenSlot. rewrite eq. reflexivity.
Qed.

Theorem sweep_law : SweepLaw.
Proof. split;[reflexivity|split;reflexivity]. Qed.

Lemma one_base n a (p:RowSweep n=true) (g:0<a) (l:a<=n) :
    Room n a 0 (n-a) (triangle (n-1)).
Proof.
  unfold RowSweep in p. apply first_aux with (i:=a) in p;[|exact l].
  assert (f:sameN a zero=false) by (apply Nat.eqb_neq;unfold zero;lia).
  unfold orB in p. rewrite f in p. exact (proj1 (cell_law _ _ _ _ _) p).
Qed.

Lemma two_base n a b (p:PairSweep n=true) (g:0<a) (l:a<b) (t:b<=n) :
    Room n a b (Reserve n-(a+b)) (triangle (n-2)).
Proof.
  unfold PairSweep in p. apply first_aux with (i:=b) in p;[|exact t].
  apply first_aux with (i:=a) in p;[|lia].
  assert (f:sameN a zero=false) by (apply Nat.eqb_neq;unfold zero;lia).
  assert (h:sameN a b=false) by (apply Nat.eqb_neq;lia).
  unfold orB in p. rewrite f,h in p. exact (proj1 (cell_law _ _ _ _ _) p).
Qed.

Lemma one_span n (p:5<=n) : 2*n-1<=triangle (n-1).
Proof.
  induction p as [|k hk ih];[cbn;lia|].
  replace (S k-1) with (S (k-1)) by lia. cbn [triangle]. lia.
Qed.

Lemma two_span n (p:8<=n) : 3*n-4<=triangle (n-2).
Proof.
  induction p as [|k hk ih];[cbn;lia|].
  replace (S k-2) with (S (k-2)) by lia. cbn [triangle]. lia.
Qed.

Theorem solo_room_law : SoloRoomLaw.
Proof.
  intros k a L slot. change (5<=k) in L. change (0<a /\ a<=k) in slot.
  change (Room k a 0 (k-a) (triangle (k-1))).
  induction L as [|n h ih].
  - exact (one_base 5 a (proj1 sweep_law) (proj1 slot) (proj2 slot)).
  - intros y lo hi. change (S n-a<=y) in lo. change (y<=triangle (S n-1)) in hi.
    replace (S n-1) with n in hi by lia.
    destruct (Nat.eq_dec a (S n)) as [top|top].
    + apply (proj2 (skip_law n a 0 y (or_introl top))).
      assert (z:n<a) by lia.
      apply (proj2 (ordinary_law n a 0 y (or_intror z) (or_introl eq_refl))),hi.
    + assert (f:0<a /\ a<=n) by lia. specialize (ih f).
      pose proof (one_span n h) as z.
      assert (g:triangle n=n+triangle (n-1)) by (destruct n;[lia|cbn [triangle];replace (S n-1) with n by lia;lia]).
      eapply span_step;[exact top|lia|exact ih|lia|lia|lia].
Qed.

Theorem duo_room_law : DuoRoomLaw.
Proof.
  intros k a b L nm. change (7<=k) in L. change (0<a /\ a<b /\ b<=k) in nm.
  change (Room k a b (Reserve k-(a+b)) (triangle (k-2))).
  induction L as [|n h ih].
  - exact (two_base 7 a b (proj1 (proj2 sweep_law)) (proj1 nm) (proj1 (proj2 nm)) (proj2 (proj2 nm))).
  - destruct (Nat.eq_dec n 7) as [f|f].
    + subst n. exact (two_base 8 a b (proj2 (proj2 sweep_law)) (proj1 nm) (proj1 (proj2 nm)) (proj2 (proj2 nm))).
    + intros y lo hi. change (2*S n-1-(a+b)<=y) in lo. change (y<=triangle (S n-2)) in hi.
      replace (S n-2) with (n-1) in hi by lia.
      destruct (Nat.eq_dec b (S n)) as [top|top].
      * apply (proj2 (skip_law n a b y (or_intror top))).
        apply (proj2 (absent n a b ltac:(lia) y)).
        assert (g:Slot n a) by (unfold Slot,both,ltN,zero,leN;lia).
        eapply (solo_room_law n a ltac:(unfold leN,five;lia) g y);[unfold leN,minus;lia|exact hi].
      * specialize (ih ltac:(lia)). pose proof (two_span n ltac:(lia)) as z.
        assert (g:triangle (n-1)=n-1+triangle (n-2)).
        { replace (n-1) with (S (n-2)) by lia. reflexivity. }
        unfold Reserve,minus,times,two,one in ih.
        eapply span_step;[lia|exact top|exact ih|lia|lia|lia].
Qed.

Lemma late (s:Row) a p (h:length s<a) : visible a p s=true.
Proof.
  induction s as [|x t ih];[reflexivity|].
  cbn [length] in h. cbn [visible].
  assert ((a=?S (length t))=false) by (apply Nat.eqb_neq;lia).
  rewrite H. apply ih. lia.
Qed.

Lemma see s a p k z (e:length s=k) :
    visible a p (z::s)=true <-> (a=S k -> z=p) /\ visible a p s=true.
Proof.
  cbn [visible]. rewrite e. destruct (a=?S k) eqn:h.
  - apply Nat.eqb_eq in h. rewrite (late s a p ltac:(lia)),Nat.eqb_eq. intuition.
  - apply Nat.eqb_neq in h. intuition.
Qed.

Lemma tail_pay (s:Row) k (h:length s=k) : triangle k<=assess (ladder k) s.
Proof.
  revert s h. induction k as [|k ih];intros s h;[cbn;lia|].
  destruct s as [|z t];[discriminate|]. cbn [length] in h. specialize (ih t ltac:(lia)).
  cbn [ladder assess triangle]. destruct (z=?0);lia.
Qed.

Lemma pay_as k z s :
    assess (ladder (S k)) (z::s)= S k+Tick (S k) z+assess (ladder k) s.
Proof. cbn [ladder assess]. unfold Tick,choose,sameN,zero. destruct (z=?0);lia. Qed.

Lemma next_witness k a b p q x : Extends (S k) a b p q x <->
    exists z y, z<=1 /\ (a=S k -> z=p) /\ (b=S k -> z=q) /\
      Extends k a b p q y /\ x=Tick (S k) z+y.
Proof.
  split.
  - intros [s [[h e] m]]. destruct (proj1 (shapes_law (S k) s) h) as [l bin].
    change (length s=S k) in l. destruct s as [|z s];[discriminate|].
    cbn [length] in l. assert (d:length s=k) by lia.
    assert (old:binary s) by exact (fun v f=>bin v (or_intror f)).
    change ((visible a p (z::s) && visible b q (z::s))=true) in m.
    rewrite andb_true_iff,(see _ _ _ k _ d),(see _ _ _ k _ d) in m.
    destruct m as [[u l1] [v l2]].
    pose proof (tail_pay s k d) as bill.
    exists z,(assess (ladder k) s-triangle k).
    split;[apply bin;left;reflexivity|]. split;[exact u|]. split;[exact v|]. split.
    + exists s. split.
      * split;[apply (proj2 (shapes_law k s));exact (conj d old)|].
        unfold eqN,addN. lia.
      * change ((visible a p s && visible b q s)=true).
        rewrite l1,l2. reflexivity.
    + change (assess (ladder (S k)) (z::s)=triangle (S k)+x) in e.
      rewrite pay_as in e. cbn [triangle] in e. lia.
  - intros [z [y [l [u [v [h0 f]]]]]]. destruct h0 as [s [[h e] m]].
    destruct (proj1 (shapes_law k s) h) as [len bin]. change (length s=k) in len.
    exists (z::s). split.
    + split.
      * apply (proj2 (shapes_law _ _)). split.
        -- change (S (length s)=S k). lia.
        -- intros a0 [<-|g];[exact l|apply bin,g].
      * change (assess (ladder (S k)) (z::s)=triangle (S k)+x).
        change (assess (ladder k) s=triangle k+y) in e. rewrite pay_as,e,f. cbn [triangle]. lia.
    + change ((visible a p (z::s) && visible b q (z::s))=true).
      change ((visible a p s && visible b q s)=true) in m.
      rewrite andb_true_iff in m.
      rewrite andb_true_iff,(see _ _ _ k _ len),(see _ _ _ k _ len). tauto.
Qed.

Lemma deposit_zero a p : Deposit 0 a p=0.
Proof. destruct a,p;reflexivity. Qed.

Lemma deposit_step a p k :
    Deposit (S k) a p=Deposit k a p+(if a=?S k then Tick (S k) p else 0).
Proof.
  unfold Deposit,atLeast,choose,zero.
  destruct (a=?S k) eqn:f.
  - apply Nat.eqb_eq in f. subst a. rewrite Nat.leb_refl.
    assert ((S k<=?k)=false) by (apply Nat.leb_gt;lia). rewrite H. reflexivity.
  - apply Nat.eqb_neq in f.
    destruct (a<=?S k) eqn:y;[apply Nat.leb_le in y|apply Nat.leb_gt in y].
    + assert ((a<=?k)=true) by (apply Nat.leb_le;lia). rewrite H. lia.
    + assert ((a<=?k)=false) by (apply Nat.leb_gt;lia). rewrite H. lia.
Qed.

Lemma charge_step k a b p q z (apart:a<>b)
    (u:a=S k -> z=p) (v:b=S k -> z=q) :
    Paid (S k) a b p q=Paid k a b p q +
      (if (a=?S k)||(b=?S k) then Tick (S k) z else 0).
Proof.
  unfold Paid,addN. rewrite !deposit_step.
  destruct (a=?S k) eqn:e,(b=?S k) eqn:f;
    try apply Nat.eqb_eq in e;try apply Nat.eqb_eq in f;cbn [orb].
  - congruence.
  - rewrite (u e). lia.
  - rewrite (v f). lia.
  - lia.
Qed.

Theorem replies_law : RepliesLaw.
Proof.
  intros k a b p q x ab hp hq.
  change (a<>b) in ab. change (p<=1) in hp. change (q<=1) in hq.
  change (Extends k a b p q x <-> exists y,OpenSlot k a b y /\ x=Paid k a b p q+y).
  revert x. induction k as [|n ih];intro x.
  - assert (t:Paid 0 a b p q=0) by (unfold Paid,addN;rewrite !deposit_zero;reflexivity).
    rewrite t. split.
    + intros [s [[h e] _]]. change (In s [[]]) in h. destruct h as [<-|[]].
      change (0=0+x) in e. exists 0. split;[reflexivity|lia].
    + intros [y [h e]]. change ((y=?0)=true) in h. apply Nat.eqb_eq in h.
      assert (x=0) as ex by lia. rewrite ex. exists []. split;[split;[left;reflexivity|reflexivity]|reflexivity].
  - rewrite next_witness. split.
    + intros [z [y [hz [u [v [hy r]]]]]]. destruct (proj1 (ih y) hy) as [w [hw f]].
      pose proof (charge_step _ _ _ _ _ _ ab u v) as g.
      destruct ((a=?S n)||(b=?S n)) eqn:seen.
      * rewrite orb_true_iff,!Nat.eqb_eq in seen.
        exists w. split;[exact (proj2 (skip_law _ _ _ _ seen) hw)|lia].
      * rewrite orb_false_iff,!Nat.eqb_neq in seen. destruct seen as [l j].
        destruct (Nat.eq_dec z 0) as [d|d].
        -- subst z. change (x=0+y) in r. exists w. split;[|lia].
           apply (proj2 (free_law n _ _ _ l j)). left;exact hw.
        -- assert (z=1) by lia. subst z. change (x=S n+y) in r.
           exists (S n+w). split;[|lia].
           apply (proj2 (free_law n _ _ _ l j)). right. split;[change (S n<=S n+w);lia|].
           unfold minus,successor. replace (S n+w-S n) with w by lia. exact hw.
    + intros [w [h e]]. destruct ((a=?S n)||(b=?S n)) eqn:seen.
      * assert (t:a=S n \/ b=S n) by (rewrite orb_true_iff,!Nat.eqb_eq in seen;exact seen).
        set (z:=if a=?S n then p else q).
        assert (u:a=S n -> z=p) by (intro l;unfold z;rewrite l,Nat.eqb_refl;reflexivity).
        assert (v:b=S n -> z=q).
        { intro l. unfold z. assert ((a=?S n)=false) by (apply Nat.eqb_neq;lia).
          rewrite H. reflexivity. }
        assert (hz:z<=1) by (unfold z;destruct (a=?S n);lia).
        pose proof (charge_step _ _ _ _ _ _ ab u v) as g. rewrite seen in g.
        exists z,(Paid n a b p q+w). split;[exact hz|]. split;[exact u|]. split;[exact v|].
        split;[apply ih;exists w;split;[apply (proj1 (skip_law n a b w t)),h|reflexivity]|lia].
      * assert (t:a<>S n /\ b<>S n) by (rewrite orb_false_iff,!Nat.eqb_neq in seen;exact seen).
        assert (u:forall z,a=S n->z=p) by (intros;lia).
        assert (v:forall z,b=S n->z=q) by (intros;lia).
        pose proof (charge_step n a b p q 0 ab (u 0) (v 0)) as g. rewrite seen in g.
        destruct (proj1 (free_law n a b w (proj1 t) (proj2 t)) h) as [z|[l z]].
        -- exists 0,(Paid n a b p q+w). split;[lia|]. split;[apply u|]. split;[apply v|].
           split;[apply ih;exists w;split;[exact z|reflexivity]|].
           change (x=0+(Paid n a b p q+w)). lia.
        -- change (S n<=w) in l. exists 1,(Paid n a b p q+(w-S n)).
           split;[lia|]. split;[apply u|]. split;[apply v|].
           split;[apply ih;exists (w-S n);split;[exact z|reflexivity]|].
           change (x=S n+(Paid n a b p q+(w-S n))). lia.
Qed.

Theorem test_one_law : TestOneLaw.
Proof.
  intros k x. unfold iffP,SingleTest,eqB,lit,SingleRange,leN,both,andB,atLeast,orB,sameN,notB,implies,eqN.
  rewrite !andb_true_iff,!Nat.leb_le,orb_true_iff,negb_true_iff,Nat.eqb_neq,Nat.eqb_eq.
  lia.
Qed.

Theorem test_two_law : TestTwoLaw.
Proof.
  intros k x. unfold iffP,DoubleTest,eqB,lit,DoubleRange,leN,both,andB,atLeast.
  rewrite andb_true_iff,!Nat.leb_le. reflexivity.
Qed.

Lemma remainder_at k a b p q x (ab:a<>b) (hp:p<=1) (hq:q<=1) :
    Extends k a b p q x <-> Paid k a b p q<=x /\ OpenSlot k a b (x-Paid k a b p q).
Proof.
  pose proof (replies_law k a b p q x ab hp hq) as h. unfold iffP in h. rewrite h. split.
  - intros [y [t e]]. change (x=Paid k a b p q+y) in e.
    split;[lia|]. replace (x-Paid k a b p q) with y by lia. exact t.
  - intros [l u]. exists (x-Paid k a b p q). split;[exact u|unfold eqN,addN;lia].
Qed.

Lemma ticks k a b p q (l:a<=k) (h:b<=k) :
    Paid k a b p q=Tick a p+Tick b q.
Proof.
  unfold Paid,addN,Deposit,choose,atLeast. apply Nat.leb_le in l,h. rewrite l,h. reflexivity.
Qed.

Lemma single_cost k a (h:a<=k) p : Paid k a 0 p 0=Tick a p.
Proof. rewrite ticks by lia. change (Tick a p+0=Tick a p). lia. Qed.

Lemma tick_range a p : Tick a p<=a.
Proof. unfold Tick,choose,zero. destruct (sameN p 0);lia. Qed.

Theorem four_law : FourLaw.
Proof.
  split;intro z.
  - pose proof (proj2 (proj1 (remainder_at 4 2 0 1 0 4 ltac:(lia) ltac:(lia) ltac:(lia)) z)) as f.
    change (false=true) in f. discriminate.
  - pose proof (proj2 (proj1 (remainder_at 4 2 0 0 0 6 ltac:(lia) ltac:(lia) ltac:(lia)) z)) as f.
    change (false=true) in f. discriminate.
Qed.

Lemma top_slot k x (p:0<k) (h:OneOpen k x) : k<=x /\ x<=triangle (k-1).
Proof.
  pose proof (h k (conj p (Nat.le_refl k))) as f.
  pose proof (proj1 (remainder_at k k 0 1 0 x ltac:(lia) ltac:(lia) ltac:(lia)) (f 1 (Nat.le_refl 1))) as a.
  pose proof (proj1 (remainder_at k k 0 0 0 x ltac:(lia) ltac:(lia) ltac:(lia)) (f 0 (Nat.le_0_l 1))) as b.
  rewrite single_cost in a,b by lia. split;[exact (proj1 a)|].
  replace (x-Tick k 0) with x in b by (change (x=x-0);lia).
  assert (u:OpenSlot k k 0 x) by exact (proj2 b).
  destruct k as [|n];[lia|]. replace (S n-1) with n by lia.
  exact (excess_law _ _ _ _ (proj1 (skip_law n (S n) 0 x (or_introl eq_refl)) u)).
Qed.

Lemma small_single k a p x (l:1<=a) (h:a<=k) (q:p<=1)
    (m:(k=3 /\ x=3) \/ (k=4 /\ x=5)) : OpenSlot k a 0 (x-Tick a p).
Proof.
  assert (c:a=1 \/ a=2 \/ a=3 \/ a=4) by lia.
  assert (d:p=0 \/ p=1) by lia.
  destruct m as [[e f]|[e f]];destruct c as [z|[z|[z|z]]];destruct d as [r|r];subst;reflexivity.
Qed.

Theorem one_line_law : OneLineLaw.
Proof.
  intros k x h. change (0<k) in h. split.
  - intro v. destruct (top_slot k x h v) as [g l].
    split;[exact g|]. split;[exact l|]. intro e. change (k=4) in e. subst k.
    change (x<=6) in l. change (x=5).
    assert (z: Slot 4 2) by (unfold Slot,both,ltN,leN,zero;lia).
    pose proof (v 2 z) as t. assert (r:x=4 \/ x=5 \/ x=6) by lia.
    destruct r as [r|[r|r]];[subst x|exact r|subst x];exfalso.
    + apply (proj1 four_law). exact (t 1 (Nat.le_refl 1)).
    + apply (proj2 four_law). exact (t 0 (Nat.le_0_l 1)).
  - intros [g [l f]] a [p q] z t.
    change (0<a) in p. change (a<=k) in q. change (k<=x) in g. change (x<=triangle (k-1)) in l.
    apply (proj2 (remainder_at k a 0 z 0 x ltac:(lia) t ltac:(lia))).
    rewrite single_cost by lia. pose proof (tick_range a z) as b. split;[lia|].
    destruct (Nat.le_gt_cases 5 k) as [u|u].
    + apply (solo_room_law k a u (conj p q));unfold leN,minus,one;lia.
    + apply small_single;try assumption.
      assert (r:k=1 \/ k=2 \/ k=3 \/ k=4) by lia.
      destruct r as [r|[r|[r|r]]];subst k.
      * change (x<=0) in l. lia.
      * change (x<=1) in l. lia.
      * change (x<=3) in l. lia.
      * right. exact (conj eq_refl (f eq_refl)).
Qed.

Lemma two_edges k x (g:2<=k) (h:TwoOpen k x) : DoubleRange k x.
Proof.
  destruct k as [|[|n]];try lia.
  assert (a:0<S n) by lia.
  assert (l:S n<S (S n)) by lia.
  pose proof (h (S n) (S (S n)) (conj a (conj l (Nat.le_refl _)))) as f.
  destruct (proj1 (replies_law (S (S n)) (S n) (S (S n)) 1 1 x ltac:(unfold neN;lia)
    (Nat.le_refl _) (Nat.le_refl _)) (f 1 1 (Nat.le_refl _) (Nat.le_refl _))) as [s [_ e]].
  destruct (proj1 (replies_law (S (S n)) (S n) (S (S n)) 0 0 x ltac:(unfold neN;lia)
    (Nat.le_0_l _) (Nat.le_0_l _)) (f 0 0 (Nat.le_0_l _) (Nat.le_0_l _))) as [t [p z]].
  unfold eqN,addN in e,z. rewrite ticks in e,z by lia.
  change (x=S n+S (S n)+s) in e. change (x=t) in z.
  pose proof (proj1 (skip_law (S n) (S n) (S (S n)) t (or_intror eq_refl)) p) as h1.
  pose proof (proj1 (skip_law n (S n) (S (S n)) t (or_introl eq_refl)) h1) as h2.
  assert (y:t<=triangle n) by exact (excess_law _ _ _ _ h2).
  unfold DoubleRange,both,leN,Reserve,minus,one,two,times.
  replace (S (S n)-2) with n by lia. lia.
Qed.

Lemma seven_min k x (l:2<=k) (w:DoubleRange k x) : 7<=k.
Proof.
  change (2*k-1<=x /\ x<=triangle (k-2)) in w.
  assert (k=2 \/ k=3 \/ k=4 \/ k=5 \/ k=6 \/ 7<=k) as p by lia.
  destruct p as [e|[e|[e|[e|[e|e]]]]];[subst|subst|subst|subst|subst|exact e];cbn in w;lia.
Qed.

Theorem any_pair_law : AnyPairLaw.
Proof.
  intros k x g. split;[exact (two_edges _ _ g)|].
  intros w a b nm p q hp hq.
  pose proof (seven_min _ _ g w) as L.
  pose proof (duo_room_law k a b L nm) as r.
  change (0<a /\ a<b /\ b<=k) in nm.
  pose proof (tick_range a p) as d. pose proof (tick_range b q) as e.
  apply (proj2 (remainder_at k a b p q x ltac:(lia) hp hq)).
  rewrite ticks by lia. change (2*k-1<=x /\ x<=triangle (k-2)) in w.
  split;[lia|]. apply r;unfold leN,Reserve,times,minus,addN,two,one;lia.
Qed.

Theorem break_law : BreakLaw.
Proof. intros k x g h. exact (seven_min _ _ g (two_edges _ _ g h)). Qed.

Theorem buyer_law : BuyerLaw.
Proof.
  intros k t g. change (2<=k) in g. assert (p:0<k) by lia.
  unfold Solo,Duo,andB,eqB,lit,atLeast,iffP,someN,both,eqN,addN,minus.
  rewrite !andb_true_iff,!Nat.leb_le. split;split.
  - intros [l z]. exists (t-triangle k). split;[lia|].
    exact (proj2 (one_line_law _ _ p) (proj1 (test_one_law _ _) z)).
  - intros [x [e h]]. replace (t-triangle k) with x by lia.
    split;[lia|exact (proj2 (test_one_law _ _) (proj1 (one_line_law _ _ p) h))].
  - intros [l z]. exists (t-triangle k). split;[lia|].
    exact (proj2 (any_pair_law _ _ g) (proj1 (test_two_law _ _) z)).
  - intros [x [e h]]. replace (t-triangle k) with x by lia.
    split;[lia|exact (proj2 (test_two_law _ _) (proj1 (any_pair_law _ _ g) h))].
Qed.

Theorem at_seven_law : AtSevenLaw.
Proof. intro s. symmetry. exact (statements_law capExample one s midBill). Qed.

Theorem first_pair_law : FirstPairLaw.
Proof.
  apply (proj2 (any_pair_law 7 14 ltac:(change (2<=7);lia))).
  change (13<=14 /\ 14<=15). lia.
Qed.

Theorem scope_law : ScopeLaw.
Proof.
  intros a b p q s. unfold View42,inRoll,whereTrue,iffP,Witness,both,eqB,lit.
  rewrite filter_In. pose proof (at_seven_law s) as h. unfold inRoll,iffP in h.
  rewrite h. reflexivity.
Qed.

Theorem full_exposure_law : FullExposureLaw.
Proof. reflexivity. Qed.

Theorem both_known_law : BothKnownLaw.
Proof.
  intros s h. pose proof (proj2 (scope_law _ _ _ _ _ ) h) as f.
  unfold inRoll in f. pose proof full_exposure_law as e. unfold FullExposureLaw,listEq in e.
  rewrite e in f. destruct f as [<-|[]]. reflexivity.
Qed.

Theorem four_prices_law : FourPricesLaw.
Proof. split;[reflexivity|]. split;[reflexivity|]. split;reflexivity. Qed.
