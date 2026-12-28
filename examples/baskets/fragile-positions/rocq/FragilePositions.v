From Stdlib Require Import Arith Lia Bool List ListDec Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip TheCallback QuietCall.

Definition Desk := Bits -> Row.
Definition everyDesk (p:Desk->Prop) := forall f, p f.
Definition someDesk (p:Desk->Prop) := exists f, p f.
Definition pairLabels : History := [[7;6];[5;4];[3;2];[1;0];[7;5];[6;4];[3;1];[2;0];[7;4];[6;5];[3;0];[2;1];[7;3];[6;2];[5;1];[4;0];[7;2];[6;3];[5;0];[4;1];[7;1];[6;0];[5;3];[4;2];[7;0];[6;1];[5;2];[4;3]].
Definition linkRows : History := [[0;0];[2;4];[1;4];[1;3];[0;0];[2;4];[0;4];[0;3];[0;0];[2;4];[0;6];[0;1];[0;0];[1;4];[0;4];[0;3];[0;0];[1;4];[0;5];[0;2];[0;0];[1;5];[0;4];[0;3];[0;0];[1;5];[0;5];[0;2]].
Definition places : Row := [0;7;6;5;4;3;2;1].
Definition atRow (v:History) (i:nat) := nth i v [].
Fixpoint joinWords (x y:Bits) : Bits :=
  match x,y with b::s,c::t=>flipReply b c::joinWords s t | _,_=>[] end.
Definition sameWord (x y:Bits) := if list_eq_dec Bool.bool_dec x y then true else false.
Definition sameRequest (s t:Row) := if list_eq_dec Nat.eq_dec s t then true else false.
Definition equalRequest (s t:Row) := s=t.
Definition foldXor (r:Row) := fold_right Nat.lxor 0 r.
Definition scaleFour (e:nat) := e/4.
Definition remFour (e:nat) := e mod 4.
Definition twentyEight : nat := 28.
Definition thirtySix : nat := 36.
Definition seventyTwo : nat := 72.
Definition twentyNine : nat := 29.
Definition seventyFour : nat := 74.
Definition seventyFive : nat := 75.
Definition padWord : Bits := [false;false;false;false;false;false;false;false].
Definition bitBlank (n:nat) := repeat false n.
Definition samples : list History := [[[0;1];[0;2];[0;3]];[[4;0];[4;2];[4;3]];[[8;0];[9;0]];[[12;0];[12;1];[12;3]];[[16;0];[17;0]];[[20;0];[21;0]];[[24;0];[24;1];[24;2]]].
Definition atSamples (t:nat) : History := nth t samples [].

Definition Errors : Row :=
indices twentyEight
.

Definition BadPositions : nat -> Row :=
fun e => atRow pairLabels e
.

Definition Marks : nat -> Bits :=
fun e => readQ places (containsN (BadPositions e))
.

Definition Delivered : nat -> nat -> Bits :=
fun i e => joinWords (Protected i) (Marks e)
.

Definition GroupId : nat -> nat :=
fun e => successor (scaleFour e)
.

Definition RootSlot : nat -> nat :=
fun e => timesN four (scaleFour e)
.

Definition Back : nat -> nat :=
fun e => addN (RootSlot e) (choose (sameN (remFour e) three) one zero)
.

Definition LeftId : nat -> nat :=
fun e => label (atRow linkRows e) zero
.

Definition RightId : nat -> nat :=
fun e => label (atRow linkRows e) one
.

Definition Channel : Bits -> nat :=
fun z => foldXor (selectN lines (fun a => atB z (minus eight a)))
.

Definition PairsCover : bool :=
andB (sameN (total Errors) twentyEight)
  (eachWord (surround padWord two) (fun x =>
    sameN (countIf Errors (fun e => sameWord (Marks e) x)) one))
.

Definition Traces : nat -> bool :=
fun e => andB (sameN (foldXor (BadPositions e)) (GroupId e))
  (belowAll eight (fun i =>
   andB (sameN (mismatch (Protected i) (Delivered i e)) two)
    (sameN (Channel (Delivered i e)) (GroupId e))))
.

Definition JoinCheck : nat -> bool :=
fun e => andB (lessB (LeftId e) eight) (andB (lessB (RightId e) eight)
   (andB (lessB (Back e) twentyEight) (andB (lessB (RootSlot e) twentyEight)
    (andB (sameN (Back (Back e)) (RootSlot e))
     (sameWord (Delivered (LeftId e) e) (Delivered (RightId e) (Back e)))))))
.

Definition ConstantError : Desk -> Prop :=
fun f => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
    (equalRequest (f (Delivered i e)) (f (Delivered zero e))))))
.

Definition Grouped : Desk -> Prop :=
fun f => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
    (equalRequest (f (Delivered i e)) (f (Delivered zero (RootSlot e)))))))
.

Definition Light : nat -> bool :=
fun t => orB (sameN t three) (orB (sameN t five) (sameN t six))
.

Definition Tariff : nat -> nat :=
fun e => choose (Light (GroupId e)) two three
.

Definition UseGroup : nat -> Row :=
fun t => chooseRow (sameN t three) (askTwo one four)
    (chooseRow (Light t) (askTwo one two) (askThree one two four))
.

Definition FromWire : Desk :=
fun z => UseGroup (Channel z)
.

Definition LocalCall : Desk :=
fun z => Pick (Origins z)
.

Definition WorksAt : Bits -> Row -> Prop :=
fun z s => both (Legal s) (CanAsk (Origins z) s)
.

Definition Honors : Desk -> Prop :=
fun f => allN (fun i => allN (fun e => implies (ltN i eight) (implies (ltN e twentyEight)
  (WorksAt (Delivered i e) (f (Delivered i e))))))
.

Definition CountAt : Desk -> nat -> nat -> nat :=
fun f i e => total (f (Delivered i e))
.

Definition Bill : Desk -> nat -> nat :=
fun f i => SumOver Errors (CountAt f i)
.

Definition Visible : Desk -> nat -> Row -> Lamp :=
fun f i s e => sameRequest (f (Delivered i e)) s
.

Definition WeightOf : nat -> View -> Lamp -> nat :=
fun n w b => SumOver (indices n) (fun e => choose (b e) (w e) zero)
.

Definition Hides : Desk -> View -> Prop :=
fun f w => allN (fun i => implies (ltN i eight) (allRows (fun s =>
  eqN (WeightOf twentyEight w (Visible f i s)) (WeightOf twentyEight w (Visible f zero s)))))
.

Definition EveryMix : Desk -> Prop :=
fun f => allMap (fun w => Hides f w)
.

Definition Uneven : View -> Prop :=
fun w => both (allN (fun e => implies (ltN e twentyEight) (ltN zero (w e))))
  (someN (fun e => someN (fun k => both (ltN e twentyEight) (both (ltN k twentyEight)
    (neN (w e) (w k))))))
.

Definition AllUneven : Desk -> Prop :=
fun f => allMap (fun w => implies (Uneven w) (Hides f w))
.

Definition Offset : nat -> View :=
fun m e => addN (power e) (timesN (power twentyEight) m)
.

Definition Extra : nat -> View :=
fun k e => choose (sameN e k) two one
.

Definition WeightedBill : Desk -> View -> nat -> nat :=
fun f w i => SumOver Errors (fun e => timesN (w e) (CountAt f i e))
.

Definition Single : View :=
fun _ => one
.

Definition UpperMass : View -> nat :=
fun w => SumOver Errors (fun e => choose (Light (GroupId e)) zero (w e))
.

Definition OptimalCost : View -> nat :=
fun w => addN (timesN two (SumOver Errors w)) (UpperMass w)
.

Definition MatchesAll : nat -> Row -> bool :=
fun t s => everyRow (atSamples t) (fun r =>
   Separates (Origins (Delivered (label r one) (label r zero))) s)
.

Definition Admissible : nat -> bool :=
fun t => everyRow (atSamples t) (fun r =>
   andB (lessB (label r one) eight) (andB (lessB (label r zero) twentyEight)
    (sameN (scaleFour (label r zero)) t)))
.

Definition Refutation : nat -> bool :=
fun t => andB (notB (MatchesAll t noneR))
  (each lines (fun a => andB (notB (MatchesAll t (oneLine a)))
   (orB (Light (successor t)) (each lines (fun d => notB (MatchesAll t (askTwo a d)))))))
.

Definition BandOK : nat -> bool :=
fun t => andB (Admissible t) (Refutation t)
.

Definition Verified : Bits -> Row -> bool :=
fun z s => andB (validQuestion s) (Separates (Origins z) s)
.

Definition Screen : nat -> bool :=
fun e => andB (sameN (total (UseGroup (GroupId e))) (Tariff e))
   (belowAll eight (fun i => Verified (Delivered i e) (UseGroup (GroupId e))))
.

Definition EqualPrice : Desk -> nat -> Prop :=
fun f n => allN (fun i => implies (ltN i eight) (eqN (Bill f i) n))
.

Definition LeastPrice : View -> nat -> Prop :=
fun w n => both (someDesk (fun f => both (Honors f)
  (both (Hides f w) (EqualPrice f n)))) (everyDesk (fun f => allN (fun i =>
    implies (Honors f) (implies (Hides f w) (implies (ltN i eight) (leN n (Bill f i)))))))
.

Definition BumpCheck : nat -> bool :=
fun i => belowAll six (fun j =>
    sameN (WeightOf twentyEight (Extra eight) (Visible LocalCall i (Panel j)))
          (WeightOf twentyEight (Extra eight) (Visible LocalCall zero (Panel j))))
.

Definition RouteCheck : nat -> bool :=
fun i => andB (sameN (Bill LocalCall i) thirtySix)
   (belowAll twentyEight (fun e => lessB (Route (Origins (Delivered i e))) six))
.

Definition InvoicePrice : Desk -> nat -> Prop :=
fun f n => both (Honors f) (both (EqualPrice f n) (everyDesk (fun g =>
    allN (fun i => implies (Honors g) (implies (ltN i eight) (leN n (Bill g i)))))))
.

Definition PairsCoverLaw : Prop :=
eqB PairsCover lit
.

Definition TraceCheckLaw : Prop :=
eqB (belowAll twentyEight Traces) lit
.

Definition JoinCheckLaw : Prop :=
eqB (belowAll twentyEight JoinCheck) lit
.

Definition TraceLaw : Prop :=
allN (fun i => allN (fun e =>
  implies (ltN i eight) (implies (ltN e twentyEight)
  (both (OnHold (Delivered i e) i) (eqN (Channel (Delivered i e)) (GroupId e))))))
.

Definition GroupLaw : Prop :=
everyDesk (fun f =>
  iffP (ConstantError f) (Grouped f))
.

Definition CompleteLaw : Prop :=
allN (fun i => allWords (fun z =>
  iffP (OnHold z i) (both (ltN i eight)
     (someN (fun e => both (ltN e twentyEight) (eqB (sameWord (Delivered i e) z) lit))))))
.

Definition OffsetLaw : Prop :=
allN (fun m =>
  Uneven (Offset m))
.

Definition PlaceLaw : Prop :=
allN (fun n => allLamps (fun b =>
  ltN (WeightOf n power b) (power n)))
.

Definition DetectLaw : Prop :=
allN (fun m => allLamps (fun b =>
  allLamps (fun a => implies (eqN (WeightOf twentyEight (Offset m) b) (WeightOf twentyEight (Offset m) a))
    (allN (fun e => implies (ltN e twentyEight) (eqB (b e) (a e)))))))
.

Definition MaskLaw : Prop :=
everyDesk (fun f =>
  iffP (EveryMix f) (ConstantError f))
.

Definition OffsetTestLaw : Prop :=
everyDesk (fun f => allN (fun m =>
  iffP (Hides f (Offset m)) (EveryMix f)))
.

Definition EveryUnevenLaw : Prop :=
everyDesk (fun f =>
  iffP (AllUneven f) (EveryMix f))
.

Definition ObstructionLaw : Prop :=
eqB (belowAll seven BandOK) lit
.

Definition ScreenLaw : Prop :=
eqB (belowAll twentyEight Screen) lit
.

Definition CannotShortenLaw : Prop :=
allN (fun t => allRows (fun s =>
  implies (ltN t seven) (implies (Legal s) (implies (eqB (MatchesAll t s) lit)
     (leN (choose (Light (successor t)) two three) (total s))))))
.

Definition PointwiseLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun e =>
  implies (Honors f) (implies (EveryMix f) (implies (ltN i eight)
   (implies (ltN e twentyEight) (leN (Tariff e) (CountAt f i e))))))))
.

Definition DispatchLaw : Prop :=
both (Honors FromWire) (EveryMix FromWire)
.

Definition AchievedLaw : Prop :=
allN (fun i => allN (fun e =>
  implies (ltN i eight) (implies (ltN e twentyEight) (eqN (CountAt FromWire i e) (Tariff e)))))
.

Definition LowerLaw : Prop :=
everyDesk (fun f => allN (fun i => allMap (fun w =>
  implies (Honors f) (implies (EveryMix f) (implies (ltN i eight)
    (leN (OptimalCost w) (WeightedBill f w i)))))))
.

Definition ExactLaw : Prop :=
allMap (fun w => allN (fun i =>
  implies (ltN i eight) (eqN (WeightedBill FromWire w i) (OptimalCost w))))
.

Definition SeventyTwoLaw : Prop :=
both (EqualPrice FromWire seventyTwo) (everyDesk (fun f => allN (fun i =>
    implies (Honors f) (implies (AllUneven f) (implies (ltN i eight) (leN seventyTwo (Bill f i)))))))
.

Definition DemandingLaw : Prop :=
allN (fun m =>
  LeastPrice (Offset m) seventyTwo)
.

Definition CounterDataLaw : Prop :=
eqB (belowAll eight BumpCheck) lit
.

Definition LocalDataLaw : Prop :=
eqB (belowAll eight RouteCheck) lit
.

Definition LocalFloorLaw : Prop :=
everyDesk (fun f => allN (fun i => allN (fun e =>
  implies (Honors f) (implies (ltN i eight) (implies (ltN e twentyEight)
    (leN (CountAt LocalCall i e) (CountAt f i e)))))))
.

Definition ThirtySixLaw : Prop :=
InvoicePrice LocalCall thirtySix
.

Definition BumpLaw : Prop :=
both (Uneven (Extra eight)) (Hides LocalCall (Extra eight))
.

Definition CounterLaw : Prop :=
LeastPrice (Extra eight) thirtySix
.

Definition FailureLaw : Prop :=
both (eqN (WeightOf twentyEight (Extra zero) (Visible LocalCall zero noneR)) five)
    (both (eqN (WeightOf twentyEight (Extra zero) (Visible LocalCall one noneR)) four)
     (deny (Hides LocalCall (Extra zero))))
.

Definition ExamplesLaw : Prop :=
both (eqN (SumOver Errors (Extra eight)) twentyNine)
   (both (eqN (OptimalCost (Extra eight)) seventyFour)
    (both (eqN (OptimalCost (Extra zero)) seventyFive)
       (eqN (WeightedBill LocalCall (Extra eight) zero) (successor thirtySix))))
.

Definition SpreadLaw : Prop :=
allN (fun m => allN (fun e =>
  implies (ltN e twentyEight)
  (both (ltN (timesN (power twentyEight) m) (Offset m e))
    (ltN (Offset m e) (timesN (power twentyEight) (successor m))))))
.



Lemma first_aux n p (h:belowAll n p=true) i (a:i<n) : p i=true.
Proof. exact (FiveFaces.first_aux n p h i a). Qed.

Lemma from_word x y (h:sameWord x y=true) : x=y.
Proof. unfold sameWord in h. destruct (list_eq_dec _ _ _);[assumption|discriminate]. Qed.

Theorem pairs_cover_law : PairsCoverLaw.
Proof. reflexivity. Qed.

Theorem trace_check_law : TraceCheckLaw.
Proof. reflexivity. Qed.

Theorem join_check_law : JoinCheckLaw.
Proof. reflexivity. Qed.

Lemma plain_width i : length (Protected i)=8.
Proof. unfold Protected,Plain,readQ. rewrite length_map. reflexivity. Qed.

Lemma width_event i e : length (Delivered i e)=8.
Proof. reflexivity. Qed.

Theorem trace_law : TraceLaw.
Proof.
  intros i e hi he.
  pose proof (first_aux 28 Traces trace_check_law e he) as b.
  unfold Traces,andB in b. apply andb_true_iff in b.
  pose proof (first_aux 8 _ (proj2 b) i hi) as t.
  apply andb_true_iff in t. destruct t as [a c]. split.
  - apply (proj2 (meaning_law _ _)). split;[exact (width_event i e)|].
    apply filter_In. split;[exact (proj2 (domain i) hi)|exact a].
  - apply Nat.eqb_eq in c. exact c.
Qed.

Lemma bind_event f (p:ConstantError f) e (h:e<28) :
    Back e<28 /\ Back (Back e)=RootSlot e /\
    f (Delivered 0 e)=f (Delivered 0 (Back e)).
Proof.
  pose proof (first_aux 28 JoinCheck join_check_law e h) as t.
  unfold JoinCheck,andB,lessB,sameN in t.
  rewrite !andb_true_iff,!Nat.ltb_lt,Nat.eqb_eq in t.
  destruct t as [l [k [v [_ [d w]]]]].
  split;[exact v|]. split;[exact d|].
  exact (eq_trans (eq_sym (p _ _ l h))
    (eq_trans (f_equal f (from_word _ _ w)) (p _ _ k v))).
Qed.

Theorem group_law : GroupLaw.
Proof.
  intro f;split.
  - intros p i e hi he.
    destruct (bind_event f p e he) as [b [t q]].
    pose proof (proj2 (proj2 (bind_event f p _ b))) as r.
    rewrite t in r. exact (eq_trans (p _ _ hi he) (eq_trans q r)).
  - intros p i e hi he.
    exact (eq_trans (p _ _ hi he) (eq_sym (p 0 e ltac:(change (0<8);lia) he))).
Qed.

Lemma flipped (x z:Bits) (len:length x=length z) :
    length (joinWords x z)=length x /\
    mismatch (bitBlank (length x)) (joinWords x z)=mismatch x z /\ joinWords x (joinWords x z)=z.
Proof.
  unfold bitBlank. revert z len.
  induction x as [|a x ih];intros [|b z] len;try discriminate;try (repeat split;reflexivity).
  cbn in len. destruct (ih z ltac:(lia)) as [p [q g]].
  destruct a,b;cbn;rewrite p,q,g;auto.
Qed.

Lemma take_one (s:Row) p (h:countIf s p=1) : exists i, In i s /\ p i=true.
Proof.
  unfold countIf in h. destruct (filter p s) as [|i w] eqn:e;[discriminate|].
  exists i. apply filter_In. rewrite e;left;reflexivity.
Qed.

Lemma word_same x y (h:x=y) : sameWord x y=true.
Proof. subst. unfold sameWord. destruct (list_eq_dec _ _ _);auto. Qed.

Lemma mask_index (bits:Batch) (assign:nat->Bits) (n:nat)
    (h:forallb (fun x=>sameN (countIf (indices n)
      (fun e=>sameWord (assign e) x)) 1) bits=true) x (b:In x bits) :
    exists e, e<n /\ assign e=x.
Proof.
  pose proof (proj1 (forallb_forall _ _) h x b) as q.
  destruct (take_one _ _ (proj1 (Nat.eqb_eq _ _) q)) as [e [r w]].
  apply in_seq in r. exists e. split;[lia|exact (from_word _ _ w)].
Qed.

Lemma find_mask x (b:In x (surround padWord two)) :
  exists e,e<28 /\ Marks e=x.
Proof.
  exact (mask_index _ Marks 28 (proj2 (proj1 (andb_true_iff _ _) pairs_cover_law)) x b).
Qed.

Lemma from_distance (x z:Bits) (len:length x=8) (lz:length z=8)
    (m:mismatch x z=2) : exists e,e<28 /\ joinWords x (Marks e)=z.
Proof.
  destruct (flipped x z (eq_trans len (eq_sym lz))) as [u [v g]].
  rewrite len in u,v.
  pose proof (proj2 (layer_law padWord 2 (joinWords x z)) (conj u (eq_trans v m))) as b.
  destruct (find_mask _ b) as [e [h w]].
  exists e. split;[exact h|exact (eq_trans (f_equal (joinWords x) w) g)].
Qed.

Lemma in_origin z i (t:In i (Origins z)) : mismatch (Protected i) z=2.
Proof.
  apply filter_In in t. destruct t as [_ m]. apply Nat.eqb_eq in m. exact m.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  intros i z;split.
  - intro h. pose proof (in_origin z i (proj2 (proj1 (meaning_law _ _) h))) as m.
    destruct (from_distance _ _ (plain_width i) (proj1 (proj2 h)) m) as [e [g w]].
    split;[exact (proj1 h)|]. exists e. split;[exact g|exact (word_same _ _ w)].
  - intros [p [e [b m]]]. exact (eq_ind (Delivered i e) (fun y=>OnHold y i)
      (proj1 (trace_law i e p b)) z (from_word _ _ m)).
Qed.
Lemma sumJoin (u v:Row) : mass (u++v)=mass u+mass v.
Proof. induction u;cbn;lia. Qed.

Lemma grow n w b :
    WeightOf (S n) w b=WeightOf n w b+(if b n then w n else 0).
Proof.
  unfold WeightOf,SumOver,mapN,indices.
  rewrite seq_S,map_app,sumJoin. cbn [map mass Nat.add]. unfold choose,zero;lia.
Qed.

Lemma double_power n : power (S n)=2*power n.
Proof. unfold power. rewrite Nat.pow_succ_r by lia. reflexivity. Qed.

Lemma pos_power n : 0 < power n.
Proof. induction n;[change (0<1);lia|rewrite double_power;lia]. Qed.

Lemma initial_power : power 0=1 /\ power 1=2.
Proof. split;reflexivity. Qed.

Local Opaque power.

Theorem offset_law : OffsetLaw.
Proof.
  intro m;split.
  - intros e _. change (0<power e+power 28*m). pose proof (pos_power e);lia.
  - exists 0,1. split;[change (0<28);lia|]. split;[change (1<28);lia|].
    change (power 0+power 28*m<>power 1+power 28*m).
    destruct initial_power as [a b];lia.
Qed.

Theorem place_law : PlaceLaw.
Proof.
  intros n b. change (WeightOf n power b<power n).
  induction n;[exact (pos_power 0)|].
  rewrite grow,double_power. destruct (b n);lia.
Qed.

Lemma readPower n b a (p:WeightOf n power b=WeightOf n power a) :
    forall e,e<n -> b e=a e.
Proof.
  induction n as [|n ih];[intros;lia|].
  rewrite !grow in p.
  pose proof (place_law n b) as l. pose proof (place_law n a) as r.
  unfold ltN in l,r.
  assert (h:b n=a n).
  { destruct (b n),(a n);try reflexivity;lia. }
  rewrite h in p. intros e he. destruct (Nat.eq_dec e n) as [->|ne];[exact h|].
  apply ih;lia.
Qed.

Lemma remainder m n b :
    WeightOf n (Offset m) b=WeightOf n power b + power 28*(m*WeightOf n Single b).
Proof.
  induction n as [|n ih].
  - change (0=0+power 28*(m*0)). nia.
  - rewrite !grow,ih.
    change (WeightOf n power b + power 28*(m*WeightOf n Single b) +
      (if b n then power n + power 28*m else 0) = WeightOf n power b +
      (if b n then power n else 0)+power 28*(m*(WeightOf n Single b+(if b n then 1 else 0)))).
    destruct (b n);nia.
Qed.

Lemma low_part k l r x y (a:x<k) (b:y<k) (p:x+k*l=y+k*r) : x=y.
Proof. destruct (Nat.lt_trichotomy l r) as [h|[h|h]];nia. Qed.

Theorem detect_law : DetectLaw.
Proof.
  intros m b a t. unfold eqN,twentyEight in t. rewrite !remainder in t.
  exact (readPower 28 b a (low_part _ _ _ _ _ (place_law _ _) (place_law _ _) t)).
Qed.

Lemma one_mix f m (t:Hides f (Offset m)) : ConstantError f.
Proof.
  intros i e hi he.
  pose proof (detect_law m _ _ (t i hi (f (Delivered 0 e))) e he) as p.
  change (sameRequest (f (Delivered i e)) (f (Delivered 0 e))=
    sameRequest (f (Delivered 0 e)) (f (Delivered 0 e))) in p.
  unfold sameRequest in p. destruct (list_eq_dec Nat.eq_dec (f (Delivered 0 e)) (f (Delivered 0 e)));[|contradiction].
  destruct (list_eq_dec _ _ _);[assumption|discriminate].
Qed.

Lemma all_mix f (p:ConstantError f) : EveryMix f.
Proof.
  intros w i hi s.
  unfold WeightOf,SumOver,mapN,Visible,eqN.
  apply f_equal,map_ext_in. intros e h. apply in_seq in h.
  rewrite (p i e hi ltac:(unfold ltN;lia)). reflexivity.
Qed.

Theorem mask_law : MaskLaw.
Proof. intro f;split;[intro h;exact (one_mix f 0 (h _))|apply all_mix]. Qed.

Theorem offset_test_law : OffsetTestLaw.
Proof. intros f m;split;[intro h;exact (all_mix _ (one_mix _ _ h))|intro h;exact (h _)]. Qed.

Theorem every_uneven_law : EveryUnevenLaw.
Proof.
  intro f;split;[intro h;exact (all_mix _ (one_mix _ 1 (h _ (offset_law 1))))|intros h w _;exact (h w)].
Qed.

Theorem obstruction_law : ObstructionLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem screen_law : ScreenLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem cannot_shorten_law : CannotShortenLaw.
Proof.
  intros t s h l p. pose proof (first_aux 7 BandOK obstruction_law _ h) as a.
  unfold BandOK,Refutation,andB in a. rewrite !andb_true_iff in a.
  destruct a as [_ [none rest]].
  change (MatchesAll t s=true) in p.
  change ((if Light (S t) then 2 else 3) <= length s).
  destruct s as [|x r].
  - change (negb (MatchesAll t [])=true) in none. rewrite p in none;discriminate.
  - destruct (l x (or_introl eq_refl)) as [v w].
    pose proof (proj1 (forallb_forall _ _) rest x (in_lines _ v w)) as b.
    apply andb_true_iff in b. destruct b as [bad g]. destruct r as [|y s].
    + change (negb (MatchesAll t [x])=true) in bad. rewrite p in bad;discriminate.
    + destruct (l y (or_intror (or_introl eq_refl))) as [u z].
      destruct s as [|c s].
      * apply orb_true_iff in g. destruct g as [g|g].
        -- change (Light (S t)=true) in g. rewrite g. apply Nat.le_refl.
        -- pose proof (proj1 (forallb_forall _ _) g y (in_lines _ u z)) as f.
           change (negb (MatchesAll t [x;y])=true) in f. rewrite p in f;discriminate.
      * cbn [length]. destruct (Light (S t));lia.
Qed.

Lemma matching f (h:Honors f) (p:EveryMix f) t (k:t<7) :
    MatchesAll t (f (Delivered 0 (4*t)))=true.
Proof.
  pose proof (first_aux 7 BandOK obstruction_law t k) as b.
  apply andb_true_iff in b. pose proof (proj1 (group_law f) (proj1 (mask_law f) p)) as g.
  unfold MatchesAll,everyRow. apply forallb_forall. intros r q.
  pose proof (proj1 (forallb_forall _ _) (proj1 b) r q) as v.
  unfold andB in v. rewrite !andb_true_iff in v.
  destruct v as [x [y d]]. apply Nat.ltb_lt in x,y. apply Nat.eqb_eq in d.
  pose proof (g _ _ x y) as e.
  change (f (Delivered (label r one) (label r zero))=f (Delivered 0 (4*scaleFour (label r zero)))) in e.
  rewrite d in e. rewrite <-e. exact (proj2 (decision_law _ _) (proj2 (h _ _ x y))).
Qed.

Theorem pointwise_law : PointwiseLaw.
Proof.
  intros f i e h p a b. change (e<28) in b.
  assert (u:belowAll 28 (fun k=>scaleFour k<?7)=true) by reflexivity.
  assert (t:scaleFour e<7) by exact (proj1 (Nat.ltb_lt _ _) (first_aux _ _ u e b)).
  pose proof (proj1 (group_law f) (proj1 (mask_law f) p) i e a b) as g.
  unfold equalRequest in g. unfold CountAt. rewrite g.
  pose proof (proj1 (h i e a b)) as ls. rewrite g in ls.
  exact (cannot_shorten_law _ _ t ls (matching _ h p _ t)).
Qed.

Lemma from_request i e (a:i<8) (b:e<28) :
    FromWire (Delivered i e)=UseGroup (GroupId e).
Proof. exact (f_equal UseGroup (proj2 (trace_law _ _ a b))). Qed.

Theorem dispatch_law : DispatchLaw.
Proof.
  split.
  - intros i e a b.
    pose proof (first_aux 28 Screen screen_law e b) as t. apply andb_true_iff in t.
    pose proof (first_aux 8 _ (proj2 t) i a) as q. apply andb_true_iff in q.
    rewrite (from_request i e a b). split.
    + intros j m. pose proof (proj1 (forallb_forall _ _) (proj1 q) j m) as v.
      rewrite andb_true_iff,!Nat.leb_le in v. exact v.
    + exact (proj1 (decision_law _ _) (proj2 q)).
  - apply all_mix. intros i e a b.
    exact (eq_trans (from_request i e a b) (eq_sym (from_request 0 e ltac:(lia) b))).
Qed.

Theorem achieved_law : AchievedLaw.
Proof.
  intros i e hi he. unfold CountAt. rewrite (from_request i e hi he).
  pose proof (first_aux 28 Screen screen_law e he) as t. apply andb_true_iff in t.
  exact (proj1 (Nat.eqb_eq _ _) (proj1 t)).
Qed.

Lemma sum_lower r f g (p:forall e,In e r -> f e<=g e) :
    SumOver r f<=SumOver r g.
Proof.
  unfold SumOver,mapN.
  induction r as [|e s ih];[apply Nat.le_refl|].
  cbn [map mass]. apply Nat.add_le_mono.
  - apply p;left;reflexivity.
  - apply ih. intros i h. apply p;right;exact h.
Qed.

Lemma sum_same r f g (p:forall e,In e r -> f e=g e) :
    SumOver r f=SumOver r g.
Proof. unfold SumOver,mapN. apply f_equal,map_ext_in. exact p. Qed.

Lemma tariff_sum w r :
    SumOver r (fun e=>w e*Tariff e)=2*SumOver r w+
      SumOver r (fun e=>choose (Light (GroupId e)) 0 (w e)).
Proof.
  unfold SumOver,mapN. induction r as [|a r ih];[reflexivity|].
  cbn [map mass]. rewrite ih.
  unfold Tariff,choose,two,three. destruct (Light (GroupId a));lia.
Qed.

Lemma edge_bound e (q:In e Errors) : e<28.
Proof. apply in_seq in q. unfold twentyEight in q. lia. Qed.

Theorem lower_law : LowerLaw.
Proof.
  intros f i w h p b.
  assert (a:SumOver Errors (fun e=>w e*Tariff e)=OptimalCost w) by exact (tariff_sum _ _).
  rewrite <-a. apply sum_lower. intros e q.
  exact (Nat.mul_le_mono_l _ _ (w e) (pointwise_law _ _ _ h p b (edge_bound _ q))).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros w i hi.
  assert (a:SumOver Errors (fun e=>w e*Tariff e)=OptimalCost w) by exact (tariff_sum _ _).
  rewrite <-a. apply sum_same. intros e q.
  exact (f_equal (fun y=>w e*y) (achieved_law _ _ hi (edge_bound _ q))).
Qed.

Theorem seventy_two_law : SeventyTwoLaw.
Proof.
  assert (t:SumOver Errors Tariff=72) by reflexivity.
  split.
  - intros i b. exact (eq_trans (sum_same Errors (CountAt FromWire i) Tariff
       (fun e q=>achieved_law _ _ b (edge_bound _ q))) t).
  - intros f i h p b.
    change (72<=SumOver Errors (CountAt f i)). rewrite <-t. apply sum_lower. intros e q.
    exact (pointwise_law _ _ _ h (proj1 (every_uneven_law _) p) b (edge_bound _ q)).
Qed.

Theorem demanding_law : DemandingLaw.
Proof.
  intro m. split.
  - exists FromWire. exact (conj (proj1 dispatch_law)
      (conj (proj2 dispatch_law _) (proj1 seventy_two_law))).
  - intros f i h p e.
    exact (proj2 seventy_two_law _ _ h (proj2 (every_uneven_law _)
      (proj1 (offset_test_law _ _) p)) e).
Qed.

Theorem counter_data_law : CounterDataLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem local_data_law : LocalDataLaw.
Proof. vm_compute. reflexivity. Qed.

Lemma tiny r s (a:LocalCost r=true) (l:Legal s)
    (w:CanAsk r s) : length r-1<=length s.
Proof.
  unfold LocalCost,andB in a. rewrite !andb_true_iff in a.
  destruct a as [m [k [v _]]].
  apply Nat.ltb_lt in m. change (length r<4) in m.
  pose proof (proj2 (decision_law _ _) w) as t.
  destruct s as [|j [|i u]].
  - apply (proj1 (FiveFaces.bool_true _ _)) in k.
    change (Separates r []=(length r<?2)) in k.
    change (Separates r []=true) in t.
    rewrite t in k. symmetry in k. apply Nat.ltb_lt in k. cbn;lia.
  - destruct (l j (or_introl eq_refl)) as [p q].
    assert (g:SingleWorks r=true).
    { apply existsb_exists. exists [j]. split;[|exact t].
      apply in_map_iff. exists j;split;[reflexivity|exact (in_lines _ p q)]. }
    pose proof (proj1 (FiveFaces.bool_true _ _) v) as u.
    change (SingleWorks r=(length r<?3)) in u.
    rewrite g in u. symmetry in u. apply Nat.ltb_lt in u. cbn;lia.
  - cbn;lia.
Qed.

Theorem local_floor_law : LocalFloorLaw.
Proof.
  intros f i e h a b.
  pose proof (proj1 (trace_law i e a b)) as p.
  pose proof (late_choice_law (Delivered i e) (proj1 (proj2 p))) as q.
  pose proof (proj2 (proj2 (question_law i _ p))) as k.
  destruct (h i e a b) as [s r].
  unfold CountAt,LocalCall,leN. unfold eqN in k.
  rewrite k. exact (tiny _ _ q s r).
Qed.

Theorem thirty_six_law : ThirtySixLaw.
Proof.
  assert (t:EqualPrice LocalCall 36).
  { intros i a. pose proof (first_aux 8 RouteCheck local_data_law i a) as p.
    apply andb_true_iff in p. exact (proj1 (Nat.eqb_eq _ _) (proj1 p)). }
  split;[|split;[exact t|]].
  - intros i e a b. destruct (question_law _ _ (proj1 (trace_law _ _ a b))) as [l [s k]].
    exact (conj l s).
  - intros g i h a. change (36<=Bill g i).
    assert (e:Bill LocalCall i=36) by exact (t _ a).
    rewrite <-e. apply sum_lower. intros u v. exact (local_floor_law _ _ _ h a (edge_bound _ v)).
Qed.

Lemma no_request s (q:~exists j,j<6 /\ Panel j=s) i (a:i<8) :
    WeightOf 28 (Extra 8) (Visible LocalCall i s)=0.
Proof.
  pose proof (first_aux 8 RouteCheck local_data_law i a) as v.
  apply andb_true_iff in v.
  refine (eq_trans _ (sum_zero Errors)). apply sum_same. intros e t.
  assert (d:Route (Origins (Delivered i e))<6).
  { exact (proj1 (Nat.ltb_lt _ _) (first_aux 28 _ (proj2 v) e (edge_bound _ t))). }
  unfold Visible,sameRequest,choose. destruct (list_eq_dec _ _ _) as [h|h];[|reflexivity].
  exfalso. apply q. exists (Route (Origins (Delivered i e))). split;[exact d|exact h].
Qed.

Lemma has_panel s : (exists j,j<6 /\ Panel j=s) \/ ~(exists j,j<6 /\ Panel j=s).
Proof.
  destruct (in_dec (list_eq_dec Nat.eq_dec) s (map Panel (seq 0 6))) as [h|h].
  - left. apply in_map_iff in h. destruct h as [j [e t]].
    apply in_seq in t. exists j;split;[lia|exact e].
  - right;intros [j [b eq]]. apply h,in_map_iff. exists j. split;[exact eq|apply in_seq;lia].
Qed.

Theorem bump_law : BumpLaw.
Proof.
  split.
  - split.
    + intros e _. change (0<(if e=?8 then 2 else 1)).
      destruct (e=?8);lia.
    + exists 0,8. change (0<28 /\ 8<28 /\ 1<>2). lia.
  - intros i a s. destruct (has_panel s) as [[j [p <-]]|u].
    + pose proof (first_aux 8 BumpCheck counter_data_law i a) as d.
      exact (proj1 (Nat.eqb_eq _ _) (first_aux 6 _ d j p)).
    + exact (eq_trans (no_request s u i a) (eq_sym (no_request s u 0 ltac:(lia)))).
Qed.

Theorem counter_law : CounterLaw.
Proof.
  split.
  - exists LocalCall. exact (conj (proj1 thirty_six_law)
      (conj (proj2 bump_law) (proj1 (proj2 thirty_six_law)))).
  - intros g i h u a. exact (proj2 (proj2 thirty_six_law) g i h a).
Qed.

Theorem failure_law : FailureLaw.
Proof.
  split;[reflexivity|split;[reflexivity|]].
  intro p. assert (h:4=5) by exact (p 1 ltac:(change (1<8);lia) []). discriminate.
Qed.

Theorem examples_law : ExamplesLaw.
Proof. repeat split;reflexivity. Qed.

Lemma power_lt a n (h:a<n) : power a<power n.
Proof.
  induction n;[lia|]. rewrite double_power. pose proof (pos_power n).
  destruct (Nat.eq_dec a n) as [->|e];[lia|specialize (IHn ltac:(lia));lia].
Qed.

Theorem spread_law : SpreadLaw.
Proof.
  intros m e a.
  change (power 28*m < power e + power 28*m /\ power e+power 28*m<power 28*S m).
  pose proof (pos_power e). pose proof (power_lt e 28 a). nia.
Qed.
