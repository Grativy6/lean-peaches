From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill.

Definition fifteen : nat := 15.
Definition label (r:Row) (i:nat) := nth i r 0.
Definition heads : History := [[0;0;0;0];[0;0;0;1];[0;0;1;0];[0;0;1;1];[0;1;0;0];[0;1;0;1];[0;1;1;0];[0;1;1;1]].
Definition early (x i:nat) := label (nth x heads []) i=?1.
Definition lessB (x y:nat) := x<?y.
Definition applyB (p:bool) (x y:bool) := if p then x else y.
Definition selectN (r:Row) (f:nat->bool) := filter f r.
Definition each (r:Row) (f:nat->bool) := forallb f r.
Definition belowAll (n:nat) (p:nat->bool) := forallb p (seq 0 n).
Definition anyBelow (n:nat) (p:nat->bool) := existsb p (seq 0 n).
Definition indices (n:nat) := seq 0 n.
Definition differentKeys (r:Row) := NoDup r.
Definition countIf (r:Row) (p:nat->bool) := length (filter p r).
Definition sameBool (p q:bool) := Bool.eqb p q.
Fixpoint together (p:nat->nat->bool) (r:Row) :=
  match r with []=>true | a::s=> forallb (p a) s && together p s end.
Definition mapHist (f:nat->Row) (r:Row) := map f r.
Definition parityN (x:nat) := x mod 2.
Definition noColumn (r:Row) (x:nat) := ~In x r.
Definition sample : Row := [0;7;11;12;13;10;6].

Definition Key : nat -> nat :=
fun a => choose (lessB a eight) a (minus fifteen a)
.

Definition Recode : nat -> bool -> bool :=
fun a q => applyB (lessB a eight) q (notB q)
.

Definition Opp : nat -> nat :=
fun i => minus seven i
.

Definition MarkAt : nat -> nat -> bool :=
fun a i => applyB (lessB i four) (early a i) (notB (early a (Opp i)))
.

Definition Answer : nat -> nat -> bool :=
fun a i => Recode a (MarkAt (Key a) i)
.

Definition Digit : bool -> nat :=
fun q => choose q one zero
.

Definition Letters : Row -> nat -> Row :=
fun r i => mapN (fun a => Digit (Answer a i)) r
.

Definition Render : Row -> History :=
fun r => mapHist (Letters r) (indices eight)
.

Definition Basis : Row -> Row :=
fun r => mapN Key r
.

Definition Tint : nat -> nat :=
fun a => parityN (countIf (indices four) (MarkAt a))
.

Definition Match : nat -> nat -> bool :=
fun a b => sameN (Tint a) (Tint b)
.

Definition Bucket : nat -> nat -> bool -> bool -> nat :=
fun a b p q => countIf (indices eight)
  (fun i => andB (sameBool (Answer a i) p) (sameBool (Answer b i) q))
.

Definition Open : nat -> nat -> bool :=
fun a b => andB (lessB zero (Bucket a b off off)) (andB (lessB zero (Bucket a b off lit))
  (andB (lessB zero (Bucket a b lit off)) (lessB zero (Bucket a b lit lit))))
.

Definition Fair : nat -> nat -> bool :=
fun a b => andB (sameN two (Bucket a b off off)) (andB (sameN two (Bucket a b off lit))
   (andB (sameN two (Bucket a b lit off)) (sameN two (Bucket a b lit lit))))
.

Definition Chain : nat -> nat -> nat -> bool :=
fun a b c => andB (Fair a b) (andB (Fair a c) (Fair b c))
.

Definition EqualView : nat -> nat -> nat -> nat -> nat -> bool :=
fun a b c i j => andB (sameBool (Answer a i) (Answer a j))
  (andB (sameBool (Answer b i) (Answer b j)) (sameBool (Answer c i) (Answer c j)))
.

Definition EqualKey : nat -> nat -> nat -> nat -> nat -> bool :=
fun a b c i j => andB (sameBool (MarkAt a i) (MarkAt a j))
  (andB (sameBool (MarkAt b i) (MarkAt b j)) (sameBool (MarkAt c i) (MarkAt c j)))
.

Definition First : nat -> nat -> nat -> nat -> bool :=
fun a b c i => notB (anyBelow i (EqualKey a b c i))
.

Definition Outcomes : nat -> nat -> nat -> nat :=
fun a b c => countIf (indices eight) (First (Key a) (Key b) (Key c))
.

Definition Distinguish : nat -> nat -> nat -> Prop :=
fun a b c => allN (fun i => allN (fun j =>
   implies (ltN i eight) (implies (ltN j i) (eqB (EqualView a b c i j) off))))
.

Definition ByKey : nat -> nat -> nat -> bool :=
fun a b c => andB (notB (sameN a b))
  (andB (notB (sameN a c)) (notB (sameN b c)))
.

Definition SheetOK : Row -> Prop :=
fun r => both (eqN (total r) seven)
  (both (allN (fun x => implies (has x r) (ltN x sixteen))) (differentKeys (Basis r)))
.

Definition Universe : Row :=
indices eight
.

Definition OtherKeys : nat -> Row :=
fun h => selectN Universe (fun i => notB (sameN h i))
.

Definition Missing : Row -> nat -> Prop :=
fun r h => both (ltN h eight) (sameBag (Basis r) (OtherKeys h))
.

Definition Family : Row -> nat -> Row :=
fun s h => selectN s (Match h)
.

Definition Clan : nat -> Row :=
fun h => Family (OtherKeys h) h
.

Definition Mix : Row -> nat -> nat :=
fun s i => parityN (countIf s (fun a => MarkAt a i))
.

Definition ApartAt : nat -> nat -> nat -> bool :=
fun i j a => notB (sameBool (MarkAt a i) (MarkAt a j))
.

Definition Distance : Row -> nat -> nat -> nat :=
fun r i j => countIf r (fun a => notB (sameBool (Answer a i) (Answer a j)))
.

Definition Ordinary : nat -> nat -> Prop :=
fun i j => both (ltN i eight) (both (ltN j eight) (both (neN i j) (neN i (Opp j))))
.

Definition Perfect : Row -> Prop :=
fun r => allN (fun i => allN (fun j => implies (Ordinary i j)
  (eqN (Distance r i j) four)))
.

Definition AllPairs : Row -> bool :=
fun r => together Open r
.

Definition byTwo : Row -> nat :=
fun s => mass (mapN (fun a => countIf s (fun b => andB (lessB a b) (Fair a b))) s)
.

Definition byThree : Row -> nat :=
fun s => mass (mapN (fun a => mass (mapN (fun b =>
    choose (lessB a b) (countIf s (fun c => andB (lessB b c) (Chain a b c))) zero) s)) s)
.

Definition MatchKeys : nat -> nat -> nat -> bool :=
fun a b c => andB (Match a b) (Match b c)
.

Definition Tally : nat -> nat -> nat -> nat :=
fun a b c => countIf Universe (First a b c)
.

Definition ToFrame : nat -> bool :=
fun h => andB (sameN (total (Clan h)) three)
  (andB (sameN (byTwo (OtherKeys h)) nine) (sameN (byThree (OtherKeys h)) five))
.

Definition Encoded : nat -> nat :=
fun a => addN (times eight (Digit (Answer a zero)))
   (addN (times four (Digit (Answer a one)))
      (addN (times two (Digit (Answer a two))) (Digit (Answer a three))))
.

Definition Crossed : nat -> nat -> bool :=
fun a b => orB
  (andB (sameN (Bucket a b off off) one) (andB (sameN (Bucket a b lit lit) one)
    (andB (sameN (Bucket a b lit off) three) (sameN (Bucket a b off lit) three))))
  (andB (sameN (Bucket a b off off) three) (andB (sameN (Bucket a b lit lit) three)
    (andB (sameN (Bucket a b lit off) one) (sameN (Bucket a b off lit) one))))
.

Definition PairAudit : nat -> nat -> bool :=
fun a b => andB (sameBool (Open a b) (notB (sameN (Key a) (Key b))))
 (andB (sameBool (Fair a b) (andB (Open a b) (Match (Key a) (Key b))))
    (sameBool (Crossed a b) (andB (Open a b) (notB (Match (Key a) (Key b))))))
.

Definition NumViews : nat -> nat -> nat -> nat :=
fun a b c => choose (ByKey a b c)
  (choose (MatchKeys a b c) eight six)
  (choose (andB (sameN a b) (sameN b c)) two four)
.

Definition TripleAudit : nat -> nat -> nat -> bool :=
fun a b c => sameN (Tally a b c) (NumViews a b c)
.

Definition PairSweepAll : bool :=
belowAll sixteen (fun a => belowAll sixteen (PairAudit a))
.

Definition TripleSweepAll : bool :=
belowAll eight (fun a => belowAll eight (fun b => belowAll eight (TripleAudit a b)))
.

Definition ExtendTest : nat -> bool :=
fun h => belowAll eight (fun i => sameN (Mix (Clan h) i) (Digit (MarkAt h i)))
.

Definition FilledTest : bool :=
belowAll eight (fun i => belowAll eight (fun j =>
    sameN (countIf Universe (ApartAt i j))
       (choose (sameN i j) zero (choose (sameN i (Opp j)) eight four))))
.

Definition FullKeyTest : bool :=
belowAll sixteen (fun a => andB (sameN (Encoded a) a)
  (belowAll eight (fun i => sameBool (Answer a (Opp i)) (notB (Answer a i)))))
.

Definition CanPick : Row -> nat -> nat -> nat -> Prop :=
fun r x y z => someN (fun a => someN (fun b => someN (fun c =>
   both (has a r) (both (has b r) (both (has c r)
     (both (eqN (Key a) x) (both (eqN (Key b) y)
       (both (eqN (Key c) z) (Distinguish a b c)))))))))
.

Definition FaceKey : nat -> nat -> nat -> nat -> Prop :=
fun h x y z => both (has x (OtherKeys h)) (both (has y (OtherKeys h))
   (both (has z (OtherKeys h)) (eqB (Chain x y z) lit)))
.

Definition EncodingLaw : Prop :=
eqB FullKeyTest lit
.

Definition PairDataLaw : Prop :=
eqB PairSweepAll lit
.

Definition ThreeDataLaw : Prop :=
eqB TripleSweepAll lit
.

Definition FrameDataLaw : Prop :=
both (eqB (belowAll eight ToFrame) lit) (eqB (belowAll eight ExtendTest) lit)
.

Definition FilledLaw : Prop :=
eqB FilledTest lit
.

Definition KeyLaw : Prop :=
allN (fun a =>
  implies (ltN a sixteen) (both (ltN (Key a) eight) (eqN (Encoded a) a)))
.

Definition OppositeLaw : Prop :=
allN (fun a => allN (fun i =>
  implies (ltN a sixteen) (implies (ltN i eight) (eqB (Answer a (Opp i)) (notB (Answer a i))))))
.

Definition SupportLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (ltN a sixteen) (implies (ltN b sixteen)
    (iffP (eqB (Open a b) lit) (neN (Key a) (Key b))))))
.

Definition BalanceLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (ltN a sixteen) (implies (ltN b sixteen)
  (both (iffP (eqB (Fair a b) lit)
     (both (neN (Key a) (Key b)) (eqN (Tint (Key a)) (Tint (Key b)))))
    (iffP (eqB (Crossed a b) lit)
     (both (neN (Key a) (Key b)) (neN (Tint (Key a)) (Tint (Key b)))))))))
.

Definition OrientLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c => allN (fun i => allN (fun j =>
  eqB (EqualView a b c i j) (EqualKey (Key a) (Key b) (Key c) i j))))))
.

Definition TallyLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c =>
  implies (ltN a sixteen) (implies (ltN b sixteen) (implies (ltN c sixteen)
    (eqN (Outcomes a b c) (NumViews (Key a) (Key b) (Key c))))))))
.

Definition DetectLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c =>
  iffP (Distinguish a b c) (eqN (Outcomes a b c) eight))))
.

Definition FacesLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c =>
  implies (ltN a sixteen) (implies (ltN b sixteen) (implies (ltN c sixteen)
    (iffP (Distinguish a b c) (eqB (Chain a b c) lit)))))))
.

Definition TwoShortLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (ltN a sixteen) (implies (ltN b sixteen) (deny (Distinguish a b b)))))
.

Definition KeysLaw : Prop :=
allRows (fun r =>
  implies (allN (fun x => implies (has x r) (ltN x sixteen)))
  (iffP (eqB (AllPairs r) lit) (differentKeys (Basis r))))
.

Definition HoleLaw : Prop :=
allRows (fun r =>
  implies (SheetOK r) (someN (fun h => Missing r h)))
.

Definition OmittedLaw : Prop :=
allRows (fun r => allN (fun h =>
  implies (Missing r h) (noColumn (Basis r) h)))
.

Definition UniqueLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun j =>
  implies (Missing r h) (implies (Missing r j) (eqN h j)))))
.

Definition StructureLaw : Prop :=
allRows (fun r => allN (fun h =>
  implies (Missing r h)
  (both (eqN (total (Family (Basis r) h)) three)
    (both (eqN (byTwo (OtherKeys h)) nine) (eqN (byThree (OtherKeys h)) five)))))
.

Definition ParityLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i =>
  implies (Missing r h) (implies (ltN i eight)
  (eqN (Mix (Family (Basis r) h) i) (Digit (Answer h i)))))))
.

Definition RoundLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allN (fun j =>
  implies (Missing r h) (implies (ltN i eight) (implies (ltN j eight)
  (eqN (Distance (push h r) i j)
    (choose (sameN i j) zero (choose (sameN i (Opp j)) eight four)))))))))
.

Definition BeforeLaw : Prop :=
allRows (fun r => allN (fun i => allN (fun j =>
  implies (SheetOK r) (implies (Ordinary i j)
  (either (eqN (Distance r i j) three) (eqN (Distance r i j) four))))))
.

Definition RepairLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun a =>
  implies (Missing r h) (implies (ltN a sixteen)
  (iffP (Perfect (push a r)) (eqN (Key a) h))))))
.

Definition TwoChoicesLaw : Prop :=
allN (fun a => allN (fun h =>
  implies (ltN a sixteen) (implies (ltN h eight)
  (iffP (eqN (Key a) h) (either (eqN a h) (eqN a (minus fifteen h)))))))
.

Definition InvoiceLaw : Prop :=
listEq (Render sample) (Ways capExample one midBill)
.

Definition ConcreteLaw : Prop :=
both (SheetOK sample) (both (Missing sample one) (both (eqN (byTwo sample) nine) (eqN (byThree sample) five)))
.

Definition TransferLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun x => allN (fun y => allN (fun z =>
  implies (SheetOK r) (implies (Missing r h) (iffP (CanPick r x y z) (FaceKey h x y z))))))))
.

Definition WitnessLaw : Prop :=
allRows (fun r =>
  implies (SheetOK r) (someN (fun a => someN (fun b => someN (fun c =>
   both (has a r) (both (has b r) (both (has c r) (Distinguish a b c))))))))
.

Definition EndLaw : Prop :=
allRows (fun r => allN (fun i =>
  implies (SheetOK r) (implies (ltN i eight) (eqN (Distance r i (Opp i)) seven))))
.

Definition GapLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun x =>
  implies (Missing r h) (implies (ltN x eight)
   (iffP (noColumn (Basis r) x) (eqN h x))))))
.



Lemma first_aux n p (h:belowAll n p=true) i (u:i<n) : p i=true.
Proof.
  unfold belowAll in h. rewrite forallb_forall in h.
  apply h,in_seq. lia.
Qed.

Theorem encoding_law : EncodingLaw.
Proof. reflexivity. Qed.

Theorem pair_data_law : PairDataLaw.
Proof. reflexivity. Qed.

Theorem three_data_law : ThreeDataLaw.
Proof. reflexivity. Qed.

Theorem frame_data_law : FrameDataLaw.
Proof. split;reflexivity. Qed.

Theorem filled_law : FilledLaw.
Proof. reflexivity. Qed.

Lemma bool_true p q : sameBool p q=true <-> p=q.
Proof. destruct p,q;cbn;intuition discriminate. Qed.

Lemma both_true p q : andB p q=true <-> p=true /\ q=true.
Proof. apply andb_true_iff. Qed.

Lemma natural_true a b : sameN a b=true <-> a=b.
Proof. apply Nat.eqb_eq. Qed.

Theorem key_law : KeyLaw.
Proof.
  intros a h. pose proof (first_aux 16 (fun x=>andB (sameN (Encoded x) x)
    (belowAll eight (fun i=>sameBool (Answer x (Opp i)) (notB (Answer x i))))) encoding_law a h) as u.
  apply both_true in u. split;[|apply natural_true;exact (proj1 u)].
  change (Key a<8). change (a<16) in h. unfold Key,choose,lessB,eight,minus,fifteen.
  destruct (a<?8) eqn:e;[apply Nat.ltb_lt in e|apply Nat.ltb_ge in e];lia.
Qed.

Theorem opposite_law : OppositeLaw.
Proof.
  intros a i h g. pose proof (first_aux 16 (fun x=>andB (sameN (Encoded x) x)
    (belowAll eight (fun j=>sameBool (Answer x (Opp j)) (notB (Answer x j))))) encoding_law a h) as u.
  apply both_true in u. apply bool_true.
  exact (first_aux _ _ (proj2 u) i g).
Qed.

Lemma pair_checked a b (p:a<16) (q:b<16) : PairAudit a b=true.
Proof. exact (first_aux sixteen (PairAudit a)
   (first_aux 16 (fun x=> belowAll sixteen (PairAudit x)) pair_data_law a p) b q). Qed.

Theorem support_law : SupportLaw.
Proof.
  intros a b h u. pose proof (pair_checked a b h u) as t.
  unfold PairAudit in t. apply both_true in t. destruct t as [p _]. apply (proj1 (bool_true _ _)) in p.
  unfold iffP,eqB,lit,neN. rewrite p. unfold notB,sameN. rewrite negb_true_iff,Nat.eqb_neq. reflexivity.
Qed.

Theorem balance_law : BalanceLaw.
Proof.
  intros a b h u. pose proof (pair_checked a b h u) as t.
  unfold PairAudit in t. rewrite !both_true in t. destruct t as [_ [p q]].
  apply (proj1 (bool_true _ _)) in p,q. pose proof (support_law a b h u) as s.
  unfold iffP,both,eqB,lit,neN,eqN in *.
  rewrite p,q,!both_true,s. unfold Match,notB,sameN.
  rewrite negb_true_iff,Nat.eqb_eq,Nat.eqb_neq. tauto.
Qed.

Lemma stable x p q :
    sameBool (Recode x p) (Recode x q)=sameBool p q.
Proof. unfold Recode,applyB. destruct (lessB x eight),p,q;reflexivity. Qed.

Theorem orient_law : OrientLaw.
Proof. intros a b c i j. unfold eqB,EqualView,EqualKey,Answer. rewrite !stable. reflexivity. Qed.

Theorem tally_law : TallyLaw.
Proof.
  intros a b c p q g.
  pose proof (first_aux 8 (fun t=>belowAll eight (fun v=>belowAll eight (TripleAudit t v)))
    three_data_law (Key a) (proj1 (key_law a p))) as x.
  pose proof (first_aux _ _ x (Key b) (proj1 (key_law b q))) as y.
  apply natural_true. exact (first_aux _ _ y (Key c) (proj1 (key_law c g))).
Qed.

Lemma fresh a b c i : First (Key a) (Key b) (Key c) i=true <->
    forall j,j<i -> EqualView a b c i j=false.
Proof.
  unfold First,notB,anyBelow. rewrite negb_true_iff.
  assert (rule:forall j, EqualView a b c i j=EqualKey (Key a) (Key b) (Key c) i j)
    by exact (orient_law a b c i).
  split.
  - intros h j t. rewrite rule.
    destruct (EqualKey (Key a) (Key b) (Key c) i j) eqn:e;[|reflexivity].
    assert (g:existsb (EqualKey (Key a) (Key b) (Key c) i) (seq 0 i)=true).
    { apply existsb_exists. exists j. split;[apply in_seq;lia|exact e]. }
    congruence.
  - intro h. destruct (existsb _ _) eqn:e;[|reflexivity].
    apply existsb_exists in e. destruct e as [j [p q]]. apply in_seq in p.
    rewrite <-rule in q. rewrite (h j ltac:(lia)) in q. discriminate.
Qed.

Lemma filter_bound (r:Row) (p:nat->bool) : length (filter p r)<=length r.
Proof.
  induction r as [|a r ih];[apply Nat.le_refl|].
  cbn [filter]. destruct (p a);cbn [length];lia.
Qed.

Lemma filter_full (r:Row) (p:nat->bool) :
    length (filter p r)=length r <-> forall i,In i r -> p i=true.
Proof.
  induction r as [|a r ih].
  - split;[intros h i f;contradiction|reflexivity].
  - cbn [length filter]. split.
    + intro h. destruct (p a) eqn:z.
      * cbn [length] in h. apply Nat.succ_inj in h.
        intros i [<-|f];[exact z|exact (proj1 ih h i f)].
      * pose proof (filter_bound r p). lia.
    + intro h. rewrite (h _ (or_introl eq_refl)). cbn [length]. f_equal.
      apply ih. intros i f. apply h. right;assumption.
Qed.

Theorem detect_law : DetectLaw.
Proof.
  intros a b c. change ((forall i j,i<8 -> j<i -> EqualView a b c i j=false) <->
   length (filter (First (Key a) (Key b) (Key c)) (seq 0 8))=length (seq 0 8)).
  rewrite filter_full. split.
  - intros h i hi. apply in_seq in hi. apply fresh. intros j hj. apply h;lia.
  - intros h i j hi hj. apply (proj1 (fresh a b c i));[apply h,in_seq;lia|exact hj].
Qed.

Lemma eight_views a b c :
    NumViews a b c=8 <-> a<>b /\ a<>c /\ b<>c /\ Tint a=Tint b /\ Tint b=Tint c.
Proof.
  unfold NumViews,ByKey,MatchKeys,Match,choose,two,four,eight,six,notB,andB,sameN.
  destruct (a=?b) eqn:x.
  { apply Nat.eqb_eq in x. cbn [negb andb]. destruct (b=?c);split;[discriminate|intuition|discriminate|intuition]. }
  apply Nat.eqb_neq in x. destruct (a=?c) eqn:y.
  { apply Nat.eqb_eq in y. cbn [negb andb]. split;[discriminate|intuition]. }
  apply Nat.eqb_neq in y. destruct (b=?c) eqn:z.
  { apply Nat.eqb_eq in z. cbn [negb andb]. split;[discriminate|intuition]. }
  apply Nat.eqb_neq in z. cbn [negb andb].
  destruct ((Tint a=?Tint b) && (Tint b=?Tint c)) eqn:e.
  - rewrite andb_true_iff,!Nat.eqb_eq in e. intuition.
  - split;[discriminate|]. intros [_ [_ [_ [f g]]]]. rewrite f,g,Nat.eqb_refl in e. discriminate.
Qed.

Theorem faces_law : FacesLaw.
Proof.
  intros a b c ha hb hc.
  pose proof (tally_law a b c ha hb hc) as x.
  pose proof (proj1 (balance_law a b ha hb)) as xy.
  pose proof (proj1 (balance_law a c ha hc)) as xz.
  pose proof (proj1 (balance_law b c hb hc)) as yz.
  pose proof (detect_law a b c) as det.
  unfold iffP,eqB,lit,both,neN,eqN,eight in *.
  change (Distinguish a b c <-> Chain a b c=true).
  unfold Chain. rewrite det,x,eight_views,!both_true,xy,xz,yz. intuition congruence.
Qed.

Theorem two_short_law : TwoShortLaw.
Proof.
  intros a b ha hb h. pose proof (proj1 (faces_law a b b ha hb hb) h) as q.
  unfold Chain,eqB,lit in q. rewrite !both_true in q. destruct q as [_ [_ z]].
  exact ((proj1 (proj1 (proj1 (balance_law b b hb hb)) z)) eq_refl).
Qed.


Theorem keys_law : KeysLaw.
Proof.
  intros r valid. change (forall x,In x r -> x<16) in valid.
  change (together Open r=true <-> NoDup (map Key r)).
  induction r as [|a r ih];[split;[intros;constructor|reflexivity]|].
  pose proof (valid a (or_introl eq_refl)) as h.
  assert (t:forall x,In x r -> x<16) by exact (fun x f=>valid _ (or_intror f)).
  cbn [together map]. rewrite andb_true_iff,forallb_forall,ih by exact t.
  split.
  - intros [p n]. constructor;[|exact n]. intro e.
    apply in_map_iff in e. destruct e as [b [z k]].
    exact (proj1 (support_law a b h (t _ k)) (p b k) (eq_sym z)).
  - intro n. inversion n as [|u l p q];subst. split;[|exact q].
    intros b k. apply (proj2 (support_law a b h (t _ k))). intro e. apply p,in_map_iff.
    exists b. exact (conj (eq_sym e) k).
Qed.

Lemma fill_gap h (b:h<8) : sameBag (h::OtherKeys h) Universe.
Proof.
  assert (e:belowAll 8 (fun j=>bagTest (j::OtherKeys j) Universe)=true) by reflexivity.
  exact (proj1 (equality_law _ _) (first_aux 8 (fun j=>bagTest (j::OtherKeys j) Universe) e h b)).
Qed.

Lemma domain x : In x Universe <-> x<8.
Proof. unfold Universe,indices,eight. rewrite in_seq. lia. Qed.

Lemma out_in x h : In x (OtherKeys h) <-> x<8 /\ h<>x.
Proof. unfold OtherKeys,selectN,notB,sameN. rewrite filter_In,domain,negb_true_iff,Nat.eqb_neq. reflexivity. Qed.

Lemma absent_from (s r:Row) : incl s r \/ exists x,In x s /\ ~In x r.
Proof.
  induction s as [|a t ih].
  - left. intros x h. contradiction.
  - destruct (in_dec Nat.eq_dec a r) as [p|p].
    + destruct ih as [f|[x [h e]]].
      * left. intros x [<-|u];[exact p|apply f,u].
      * right. exists x. split;[right;exact h|exact e].
    + right. exists a. split;[left;reflexivity|exact p].
Qed.

Theorem hole_law : HoleLaw.
Proof.
  intros r [len [g nd]]. change (length r=7) in len.
  assert (n:length (Basis r)=7) by (unfold Basis,mapN;rewrite length_map;exact len).
  assert (all:incl (Basis r) Universe).
  { intros x p. unfold Basis,mapN in p. apply in_map_iff in p.
    destruct p as [a [<- h]]. apply domain. exact (proj1 (key_law a (g a h))). }
  destruct (absent_from Universe (Basis r)) as [inc|[h [hh miss]]].
  - assert (dn:NoDup Universe) by (apply seq_NoDup).
    pose proof (NoDup_incl_length dn inc) as l. change (8<=length (Basis r)) in l. lia.
  - exists h. split;[apply domain,hh|].
    apply (Permutation_cons_inv (a:=h)). eapply Permutation_trans;[|apply Permutation_sym,fill_gap,domain,hh].
    apply NoDup_Permutation_bis.
    + constructor;[exact miss|exact nd].
    + change (8<=S (length (Basis r))). lia.
    + intros x [<-|f];[exact hh|apply all,f].
Qed.

Theorem omitted_law : OmittedLaw.
Proof.
  intros r h g p. pose proof (Permutation_in h (proj2 g) p) as e.
  exact (proj2 (proj1 (out_in _ _) e) eq_refl).
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  intros r h j p q. destruct (Nat.eq_dec h j) as [e|e];[exact e|exfalso].
  apply (omitted_law _ _ q). eapply Permutation_in;[apply Permutation_sym;exact (proj2 p)|].
  apply out_in. exact (conj (proj1 q) e).
Qed.

Lemma filter_same (p:nat->bool) r s (h:sameBag r s) :
    sameBag (filter p r) (filter p s).
Proof.
  unfold sameBag in *. induction h.
  - apply Permutation_refl.
  - cbn [filter]. destruct (p x);[apply perm_skip|];assumption.
  - cbn [filter]. destruct (p x),(p y);try apply Permutation_refl. apply perm_swap.
  - eapply Permutation_trans;eassumption.
Qed.

Theorem structure_law : StructureLaw.
Proof.
  intros r h p. pose proof (first_aux 8 ToFrame (proj1 frame_data_law) h (proj1 p)) as e.
  unfold ToFrame in e. rewrite !both_true,!natural_true in e. destruct e as [a b].
  split;[|exact b].
  exact (eq_trans (Permutation_length (filter_same (Match h) _ _ (proj2 p))) a).
Qed.

Theorem parity_law : ParityLaw.
Proof.
  intros r h i p f. pose proof (first_aux 8 ExtendTest (proj2 frame_data_law) h (proj1 p)) as e.
  unfold ExtendTest in e.
  assert (k:Mix (Family (Basis r) h) i=Mix (Clan h) i).
  { exact (f_equal parityN (Permutation_length (filter_same (fun a=>MarkAt a i) _ _
       (filter_same (Match h) _ _ (proj2 p))))). }
  assert (g:lessB h eight=true) by (apply Nat.ltb_lt;exact (proj1 p)).
  unfold eqN,Answer,Recode,applyB,Key,choose. rewrite k,g.
  exact (proj1 (natural_true _ _) (first_aux _ _ e i f)).
Qed.


Lemma canonical h (p:h<8) : Key h=h.
Proof. unfold Key,choose,lessB,eight. apply Nat.ltb_lt in p. rewrite p. reflexivity. Qed.

Lemma row_distance r i j :
    Distance r i j = countIf (Basis r) (ApartAt i j).
Proof.
  induction r as [|a t ih];[reflexivity|]. unfold Distance,countIf,Basis,mapN in *.
  cbn [filter map].
  assert (e:sameBool (Answer a i) (Answer a j)=
       sameBool (MarkAt (Key a) i) (MarkAt (Key a) j)) by exact (stable _ _ _).
  rewrite e. unfold ApartAt in *. destruct (notB _);cbn [length];congruence.
Qed.

Lemma repaired r h (p:Missing r h) : sameBag (Basis (h::r)) Universe.
Proof.
  change (sameBag (Key h::Basis r) Universe). rewrite (canonical h (proj1 p)).
  eapply Permutation_trans;[apply perm_skip;exact (proj2 p)|apply fill_gap;exact (proj1 p)].
Qed.

Theorem round_law : RoundLaw.
Proof.
  intros r h i j p x y.
  pose proof (first_aux 8 (fun u=> belowAll eight (fun t=>
    sameN (countIf Universe (ApartAt u t))
       (choose (sameN u t) zero (choose (sameN u (Opp t)) eight four)))) filled_law i x) as e.
  unfold eqN. rewrite row_distance.
  exact (eq_trans (Permutation_length (filter_same (ApartAt i j) _ _ (repaired r h p)))
    (proj1 (natural_true _ _) (first_aux _ _ e j y))).
Qed.

Lemma round_ordinary r h i j (p:Missing r h) (t:Ordinary i j) :
    Distance (h::r) i j=4.
Proof.
  destruct t as [x [y [z v]]]. pose proof (round_law r h i j p x y) as g.
  unfold eqN,push in g. rewrite g. unfold neN in z,v.
  apply Nat.eqb_neq in z,v. unfold choose,sameN. rewrite z,v. reflexivity.
Qed.

Lemma grows r a i j :
    Distance (a::r) i j=Distance r i j+Digit (ApartAt i j (Key a)).
Proof.
  rewrite !row_distance. unfold countIf,Basis,mapN. cbn [map filter].
  unfold Digit,choose,one,zero. destruct (ApartAt i j (Key a));cbn [length];lia.
Qed.

Theorem before_law : BeforeLaw.
Proof.
  intros r i j h f. destruct (hole_law _ h) as [k p].
  pose proof (round_ordinary _ _ _ _ p f) as t. rewrite grows in t.
  change (Distance r i j=3 \/ Distance r i j=4).
  unfold Digit,choose,one,zero in t. destruct (ApartAt i j (Key k));lia.
Qed.

Lemma identify x (t:x<8) :
    x=4*Digit (ApartAt 0 1 x)+2*Digit (ApartAt 0 2 x)+Digit (ApartAt 0 3 x).
Proof.
  set (f:=fun a=>sameN a (4*Digit (ApartAt 0 1 a)+2*Digit (ApartAt 0 2 a)+Digit (ApartAt 0 3 a))).
  assert (e:belowAll 8 f=true) by reflexivity.
  exact (proj1 (natural_true _ _) (first_aux 8 f e x t)).
Qed.

Theorem repair_law : RepairLaw.
Proof.
  intros r h a p valid. split.
  - intro t.
    assert (same:forall j,0<j -> j<4 -> Digit (ApartAt 0 j (Key a))=Digit (ApartAt 0 j h)).
    { intros j x y.
      assert (e:Ordinary 0 j) by (unfold Ordinary,both,ltN,eight,neN,Opp,minus,seven;lia).
      pose proof (round_ordinary _ _ _ _ p e) as g.
      assert (b:Distance (a::r) 0 j=4) by exact (t _ _ e).
      rewrite grows,(canonical h (proj1 p)) in g. rewrite grows in b. lia. }
    pose proof (identify (Key a) (proj1 (key_law a valid))) as v.
    rewrite (same 1),(same 2),(same 3) in v by lia.
    exact (eq_trans v (eq_sym (identify h (proj1 p)))).
  - intros u i j e. pose proof (round_ordinary _ _ _ _ p e) as g.
    change (Distance (a::r) i j=4). unfold eqN in u.
    rewrite grows,(canonical h (proj1 p)) in g. rewrite grows,u. exact g.
Qed.

Theorem two_choices_law : TwoChoicesLaw.
Proof.
  intros a h p g. change (a<16) in p. change (h<8) in g.
  change (Key a=h <-> a=h \/ a=15-h). unfold Key,choose,lessB,eight,minus,fifteen.
  destruct (a<?8) eqn:e;[apply Nat.ltb_lt in e|apply Nat.ltb_ge in e];lia.
Qed.

Theorem invoice_law : InvoiceLaw.
Proof. reflexivity. Qed.

Theorem concrete_law : ConcreteLaw.
Proof.
  assert (b:forall x,In x sample->x<16).
  { intro x. unfold sample. cbn [In]. lia. }
  assert (a:AllPairs sample=true) by reflexivity.
  assert (p:bagTest (Basis sample) (OtherKeys one)=true) by reflexivity.
  split;[split;[reflexivity|exact (conj b (proj1 (keys_law _ b) a))]|].
  split;[split;[change (1<8);lia|apply equality_law,p]|split;reflexivity].
Qed.


Lemma project a b c (ha:a<16) (hb:b<16) (hc:c<16) :
    Distinguish a b c <-> Chain (Key a) (Key b) (Key c)=true.
Proof.
  assert (x:Key a<8) by exact (proj1 (key_law _ ha)).
  assert (y:Key b<8) by exact (proj1 (key_law _ hb)).
  assert (z:Key c<8) by exact (proj1 (key_law _ hc)).
  pose proof (faces_law (Key a) (Key b) (Key c)
    ltac:(change (Key a<16);lia) ltac:(change (Key b<16);lia) ltac:(change (Key c<16);lia)) as d.
  assert (p:Outcomes a b c=Outcomes (Key a) (Key b) (Key c)).
  { unfold Outcomes. rewrite (canonical _ x),(canonical _ y),(canonical _ z). reflexivity. }
  pose proof (detect_law a b c) as e. change (Distinguish a b c <-> Outcomes a b c=8) in e. rewrite p in e.
  exact (iff_trans e (iff_trans (iff_sym (detect_law _ _ _)) d)).
Qed.

Lemma mapped r h (p:Missing r h) x : In x (OtherKeys h) <-> exists a, In a r /\ Key a=x.
Proof.
  split.
  - intro t. pose proof (Permutation_in _ (Permutation_sym (proj2 p)) t) as q.
    unfold Basis,mapN in q. apply in_map_iff in q. destruct q as [a [u g]]. exists a. tauto.
  - intros [a [u g]]. eapply Permutation_in;[exact (proj2 p)|].
    unfold Basis,mapN. apply in_map_iff. exists a. tauto.
Qed.

Theorem transfer_law : TransferLaw.
Proof.
  intros r h x y z s g. pose proof (proj1 (proj2 s)) as t. split.
  - intros [a [b [c [u [v [w [p [q [d f]]]]]]]]].
    unfold eqN in p,q,d. subst x. subst y. subst z.
    split;[apply (proj2 (mapped _ _ g _));exists a;auto|].
    split;[apply (proj2 (mapped _ _ g _));exists b;auto|].
    split;[apply (proj2 (mapped _ _ g _));exists c;auto|].
    exact (proj1 (project _ _ _ (t _ u) (t _ v) (t _ w)) f).
  - intros [u [v [w f]]].
    destruct (proj1 (mapped _ _ g _) u) as [a [x1 <-]].
    destruct (proj1 (mapped _ _ g _) v) as [b [y1 <-]].
    destruct (proj1 (mapped _ _ g _) w) as [c [z1 <-]].
    exists a,b,c. repeat split;try reflexivity;try assumption.
    exact (proj2 (project _ _ _ (t _ x1) (t _ y1) (t _ z1)) f).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros r s. destruct (hole_law r s) as [h p].
  assert (e:exists x y z,FaceKey h x y z).
  { destruct (in_dec Nat.eq_dec h [0;3;5]) as [q|q];cbn [In] in q.
    - exists 1,2,4. split;[apply out_in;lia|]. split;[apply out_in;lia|].
      split;[apply out_in;lia|reflexivity].
    - exists 0,3,5. split;[apply out_in;lia|]. split;[apply out_in;lia|].
      split;[apply out_in;lia|reflexivity]. }
  destruct e as [x [y [z d]]].
  destruct (proj2 (transfer_law _ _ _ _ _ s p) d) as [a [b [c [u [v [w [_ [_ [_ f]]]]]]]]].
  exists a,b,c. exact (conj u (conj v (conj w f))).
Qed.

Theorem end_law : EndLaw.
Proof.
  intros r i s k. destruct (hole_law _ s) as [h p].
  change (i<8) in k. assert (t:Opp i<8) by (change (7-i<8);lia).
  assert (a:Opp (Opp i)=i) by (change (7-(7-i)=i);lia).
  assert (b:i<>Opp i) by (change (i<>7-i);lia).
  pose proof (round_law _ _ _ _ p k t) as q.
  unfold eqN,push in q.
  assert (f:Distance (h::r) i (Opp i)=8).
  { rewrite q,a. unfold choose,sameN. apply Nat.eqb_neq in b. rewrite b,Nat.eqb_refl. reflexivity. }
  assert (l:Distance r i (Opp i)<=7).
  { assert (y:length r=7) by exact (proj1 s). rewrite <-y. apply filter_bound. }
  rewrite grows in f. change (Distance r i (Opp i)=7).
  unfold Digit,choose,one,zero in f. destruct (ApartAt _ _ _) in f;lia.
Qed.

Theorem gap_law : GapLaw.
Proof.
  intros r h x p u. change (x<8) in u.
  split.
  - intro z. destruct (Nat.eq_dec h x) as [e|e];[exact e|exfalso].
    apply z. eapply Permutation_in;[apply Permutation_sym;exact (proj2 p)|].
    apply out_in. exact (conj u e).
  - intro g. unfold eqN in g. subst x. exact (omitted_law _ _ p).
Qed.
