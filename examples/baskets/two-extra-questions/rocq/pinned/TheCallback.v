From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip.

Fixpoint strings (n:nat) : Batch :=
  match n with 0=>[[]] | S k=>map (cons false) (strings k) ++ map (cons true) (strings k) end.
Definition profiles (f:Bits->Row) (v:Batch) : History := map f v.
Definition freq (v:History) (t:Row) := length (filter (fun a=>
   if list_eq_dec Nat.eq_dec a t then true else false) v).
Definition nrows (v:History) (p:Row->bool) := length (filter p v).
Definition everyRow (v:History) (p:Row->bool) := forallb p v.
Definition eachWord (v:Batch) (p:Bits->bool) := forallb p v.
Definition listed (v:History) (p:Row->bool) := existsb p v.
Definition containsN (r:Row) (i:nat) := existsb (Nat.eqb i) r.
Definition someRows (p:Row->Prop) := exists r,p r.
Definition someWord (p:Bits->Prop) := exists x, p x.
Definition lastCall : Bits := [false;false;true;true;false;true;true;false].
Definition lines : Row := [1;2;3;4;5;6;7].
Definition noneR : Row := [].
Definition oneLine (a:nat) : Row := [a].
Definition askTwo (a b:nat) : Row := [a;b].
Definition askThree (a b c:nat) : Row := [a;b;c].
Definition costSet : Row := [0;2;3].
Definition flipReply (p:bool) (q:bool) := negb (Bool.eqb p q).
Definition uniteAll (s:Row) (f:nat->History) : History := flat_map f s.
Definition keepPlans (v:History) (f:Row->bool) := filter f v.
Fixpoint readPanel (f:nat->bool) (r:Row) : nat :=
  match r with []=>0 | j::s=>Digit (f j)+2*readPanel f s end.
Definition thirtyTwo : nat := 32.
Definition fortyEight : nat := 48.
Definition oneTwelve : nat := 112.
Definition twoTwentyFour : nat := 224.
Definition sizeOfMap (v:History) := length v.
Definition tableMap : History := [[1;2;4];[1;2;7];[1;4;7];[2;4;7];[3;5;6]].

Definition Origins : Bits -> Row :=
fun z => selectN Universe (fun i => sameN (mismatch (Protected i) z) two)
.

Definition OnHold : Bits -> nat -> Prop :=
fun z i => both (ltN i eight) (both (eqN (width z) eight)
  (both (leN (mismatch (Protected i) z) two) (eqN (Counter z) zero)))
.

Definition Panels : History :=
profiles Origins (strings eight)
.

Definition SignatureOf : Bits -> Row :=
fun m => selectN Universe (atB m)
.

Definition ModelCount : Row -> nat :=
fun s => choose (sameN (total s) zero) (addN oneTwelve thirtyTwo)
  (choose (andB (lessB (total s) four) (together (fun i j => notB (sameN i (Opp j))) s))
    (power (minus three (total s))) zero)
.

Definition FaceCheck : Bits -> bool :=
fun m => sameN (freq Panels (SignatureOf m)) (ModelCount (SignatureOf m))
.

Definition Span : nat -> nat :=
fun n => nrows Panels (fun r => sameN (total r) n)
.

Definition SameHold : nat -> nat -> Prop :=
fun i j => someWord (fun z => both (OnHold z i) (OnHold z j))
.

Definition Encounter : nat -> nat -> bool :=
fun i j => listed Panels (fun s => andB (containsN s i) (containsN s j))
.

Definition Safe : View -> Prop :=
fun f => allWords (fun z => allN (fun i => allN (fun j =>
  implies (OnHold z i) (implies (OnHold z j) (implies (eqN (f i) (f j)) (eqN i j))))))
.

Definition Colors : View -> Prop :=
fun f => allN (fun i => allN (fun j =>
  implies (Ordinary i j) (neN (f i) (f j))))
.

Definition TestEdge : nat -> nat -> bool :=
fun i j => sameBool (Encounter i j) (notB (sameN i (Opp j)))
.

Definition Bounded : nat -> View -> Prop :=
fun n f => allN (fun i => implies (ltN i eight) (ltN (f i) n))
.

Definition FourNames : View -> Prop :=
fun f => allN (fun i => allN (fun j =>
  implies (ltN i four) (implies (ltN j four) (implies (eqN (f i) (f j)) (eqN i j)))))
.

Definition Twinned : View -> Prop :=
fun f => allN (fun i => implies (ltN i eight) (eqN (f i) (f (Opp i))))
.

Definition Rate : nat -> nat -> bool :=
fun i a => atB (Plain sample i) (minus seven a)
.

Definition Questions : Row -> View :=
fun s i => readPanel (Rate i) s
.

Definition KeyReply : View :=
fun i => addN (timesN two (Digit (flipReply (Rate i one) (Rate i two))))
  (Digit (flipReply (Rate i two) (Rate i four)))
.

Definition KeyOK : bool :=
belowAll eight (fun i => andB (lessB (KeyReply i) four)
    (belowAll eight (fun j => orB (sameN i j)
      (orB (sameN i (Opp j)) (notB (sameN (KeyReply i) (KeyReply j)))))))
.

Definition Fold : nat -> nat :=
fun i => least i (Opp i)
.

Definition SeparateAll : View -> Prop :=
fun f => allN (fun i => allN (fun j => implies (ltN i eight)
  (implies (ltN j eight) (implies (eqN (f i) (f j)) (eqN i j)))))
.

Definition Counterexample : bool :=
andB (sameN (Questions (askTwo six three) zero) two)
    (andB (sameN (Questions (askTwo six three) two) one)
          (sameN (Questions (askTwo six three) three) three))
.

Definition UniqueOn : Row -> View -> Prop :=
fun r f => allN (fun i => allN (fun j => implies (has i r)
  (implies (has j r) (implies (eqN (f i) (f j)) (eqN i j)))))
.

Definition Separates : Row -> Row -> bool :=
fun r s => each r (fun i => each r (fun j => orB (sameN i j)
  (notB (sameN (Questions s i) (Questions s j)))))
.

Definition Legal : Row -> Prop :=
fun s => allN (fun a => implies (has a s) (both (leN one a) (leN a seven)))
.

Definition AllPairsToAsk : History :=
uniteAll lines (fun a => mapHist (askTwo a) (selectN lines (lessB a)))
.

Definition AllTriplesToAsk : History :=
uniteAll lines (fun a => uniteAll (selectN lines (lessB a)) (fun d =>
  mapHist (askThree a d) (selectN lines (lessB d))))
.

Definition BestTriples : History :=
keepPlans AllTriplesToAsk (Separates Universe)
.

Definition SingleWorks : Row -> bool :=
fun r => listed (mapHist oneLine lines) (Separates r)
.

Definition DoubleWorks : Row -> bool :=
fun r => listed AllPairsToAsk (Separates r)
.

Definition LocalCost : Row -> bool :=
fun r => andB (lessB (total r) four)
  (andB (sameBool (Separates r noneR) (lessB (total r) two))
    (andB (sameBool (SingleWorks r) (lessB (total r) three)) (DoubleWorks r)))
.

Definition RateCheck : bool :=
belowAll eight (fun i => each lines (fun a =>
  flipReply (Rate i a) (Rate (Opp i) a)))
.

Definition PairBlock : bool :=
each lines (fun a => andB (notB (Separates Universe (oneLine a)))
    (each lines (fun d => notB (Separates Universe (askTwo a d)))))
.

Definition CanAsk : Row -> Row -> Prop :=
fun r s => UniqueOn r (Questions s)
.

Definition ChooseAfter : Bits -> bool :=
fun z => LocalCost (Origins z)
.

Definition BestFixed : Row -> Prop :=
fun s => Safe (Questions s)
.

Definition SizeTally : nat :=
addN (Span one) (addN (Span two) (Span three))
.

Definition Events : nat :=
addN (Span one) (addN (timesN two (Span two)) (timesN three (Span three)))
.

Definition WordsLaw : Prop :=
allN (fun n => allWords (fun z =>
  iffP (memberB z (strings n)) (eqN (width z) n)))
.

Definition DistinctLaw : Prop :=
allN (fun n =>
  both (onceB (strings n)) (eqN (cards (strings n)) (power n)))
.

Definition MeaningLaw : Prop :=
allWords (fun z => allN (fun i =>
  iffP (OnHold z i) (both (eqN (width z) eight) (has i (Origins z)))))
.

Definition IncidenceLaw : Prop :=
eqB (eachWord (strings eight) FaceCheck) lit
.

Definition MultiplicityLaw : Prop :=
allWords (fun x =>
  implies (eqN (width x) eight) (eqN (freq Panels (SignatureOf x)) (ModelCount (SignatureOf x))))
.

Definition CensusLaw : Prop :=
both (eqN (Span one) thirtyTwo) (both (eqN (Span two) fortyEight) (eqN (Span three) thirtyTwo))
.

Definition EdgesLaw : Prop :=
eqB (belowAll eight (fun i => belowAll eight (TestEdge i))) lit
.

Definition EncounterLaw : Prop :=
allN (fun i => allN (fun j =>
  iffP (SameHold i j) (both (ltN i eight) (both (ltN j eight) (neN i (Opp j))))))
.

Definition ColorsLaw : Prop :=
allMap (fun f =>
  iffP (Safe f) (Colors f))
.

Definition FourNamesLaw : Prop :=
allMap (fun f =>
  implies (Safe f) (FourNames f))
.

Definition SaturatedLaw : Prop :=
allMap (fun f => allN (fun a =>
  implies (FourNames f) (implies (Bounded four f) (implies (ltN a four)
    (someN (fun i => both (ltN i four) (eqN (f i) a)))))))
.

Definition FourLabelsLaw : Prop :=
allMap (fun f =>
  implies (Bounded four f) (iffP (Safe f) (both (FourNames f) (Twinned f))))
.

Definition KeyReplyLaw : Prop :=
both (Bounded four KeyReply) (Safe KeyReply)
.

Definition CapacityLaw : Prop :=
allN (fun n =>
  iffP (someMap (fun f => both (Bounded n f) (Safe f))) (leN four n))
.

Definition ChallengeLaw : Prop :=
both (sameBag (Origins lastCall) costSet) (eqB Counterexample lit)
.

Definition DecisionLaw : Prop :=
allRows (fun r => allRows (fun s =>
  iffP (eqB (Separates r s) lit) (CanAsk r s)))
.

Definition AfterLaw : Prop :=
eqB (everyRow Panels LocalCost) lit
.

Definition LateChoiceLaw : Prop :=
allWords (fun z =>
  implies (eqN (width z) eight) (eqB (ChooseAfter z) lit))
.

Definition NewOrderLaw : Prop :=
allWords (fun z =>
  implies (eqN (width z) eight) (someRows (fun s => both (Legal s)
    (both (leN (total s) two) (CanAsk (Origins z) s)))))
.

Definition TestLinesLaw : Prop :=
both (eqB RateCheck lit) (eqB PairBlock lit)
.

Definition FixedLaw : Prop :=
allRows (fun s =>
  implies (Legal s) (iffP (BestFixed s) (eqB (Separates Universe s) lit)))
.

Definition ThreeNeededLaw : Prop :=
allRows (fun s =>
  implies (Legal s) (implies (BestFixed s) (leN three (total s))))
.

Definition BestLaw : Prop :=
listEq BestTriples tableMap
.

Definition DeliveryLaw : Prop :=
both (eqN SizeTally oneTwelve) (eqN Events twoTwentyFour)
.

Lemma first_aux (b:bool) (v:Batch) (p:NoDup v) : NoDup (map (cons b) v).
Proof. exact (cons_unique b v p). Qed.

Theorem words_law : WordsLaw.
Proof.
  intros n z. unfold iffP,memberB,eqN,width. revert z.
  induction n as [|n ih];intros [|b z];cbn [strings length In];try (intuition congruence).
  - rewrite in_app_iff,!in_map_iff. split;[intros [[v [e _]]|[v [e _]]]|intro];discriminate.
  - rewrite in_app_iff,!included,!ih. destruct b;intuition (try discriminate;try lia).
Qed.

Theorem distinct_law : DistinctLaw.
Proof.
  intro n. unfold both,onceB,eqN,cards,power.
  induction n as [|n [nd k]].
  - split;[repeat constructor;auto|reflexivity].
  - cbn [strings]. split.
    + apply NoDup_app;try (apply first_aux;exact nd).
      intros b p q. apply in_map_iff in p,q. destruct p as [t [<- _]], q as [v [e _]]. discriminate.
    + rewrite length_app,!length_map. change (length (strings n)+length (strings n)=2^S n). rewrite Nat.pow_succ_r;lia.
Qed.

Theorem meaning_law : MeaningLaw.
Proof.
  intros z i.
  assert (len:length (Protected i)=8) by (unfold Protected,Plain,readQ;rewrite length_map;reflexivity).
  assert (m:In i (Origins z)<->i<8 /\ mismatch (Protected i) z=2).
  { unfold Origins,selectN,sameN. rewrite filter_In,Nat.eqb_eq,domain. reflexivity. }
  split.
  - intros [hi [hz [b g]]]. split;[exact hz|]. apply m. split;[exact hi|].
    change (length z=8) in hz. change (mismatch (Protected i) z<=2) in b.
    destruct (Nat.eq_dec (mismatch (Protected i) z) 2) as [h|h];[exact h|].
    pose proof (proj2 (safety_law _ _ (proj1 concrete_law) (proj1 (proj2 concrete_law)))) as p.
    assert (q:AtMostOne (Protected i) z=true) by (apply near_iff;lia).
    pose proof (recovery_law _ _ _ _ p ltac:(change (3<=4);lia) i z (proj2 (domain i) hi) q) as f.
    change (Counter z=S i) in f. change (Counter z=0) in g. lia.
  - intros [hz mem]. destruct (proj1 m mem) as [hi w].
    assert (b:In z (surround (Protected i) 2)).
    { apply (proj2 (layer_law _ _ _)). split;[exact (eq_trans hz (eq_sym len))|exact w]. }
    split;[exact hi|]. split;[exact hz|]. split;[change (mismatch (Protected i) z<=2);lia|].
    exact (all_doubles_law _ _ _ _ (proj1 concrete_law) (proj1 (proj2 concrete_law)) hi b).
Qed.

Theorem census_law : CensusLaw.
Proof. repeat split;reflexivity. Qed.

Theorem edges_law : EdgesLaw.
Proof. reflexivity. Qed.

Theorem incidence_law : IncidenceLaw.
Proof. reflexivity. Qed.

Theorem multiplicity_law : MultiplicityLaw.
Proof.
  intros x w. pose proof incidence_law as t.
  change (forallb FaceCheck (strings 8)=true) in t.
  pose proof (proj1 (forallb_forall _ _) t x (proj2 (words_law 8 x) w)) as u.
  apply Nat.eqb_eq in u. exact u.
Qed.

Lemma belongs r i : containsN r i=true <-> In i r.
Proof.
  unfold containsN. rewrite existsb_exists.
  split;[intros [j [p q]];apply Nat.eqb_eq in q;now subst|].
  intro h;exists i. split;[exact h|apply Nat.eqb_refl].
Qed.

Lemma exposed i j (p:i<8) (q:j<8) : Encounter i j=true <-> i<>Opp j.
Proof.
  pose proof (FiveFaces.first_aux 8 (TestEdge i)
    (FiveFaces.first_aux 8 (fun a=>belowAll eight (TestEdge a)) edges_law i p) j q) as c.
  unfold TestEdge in c. rewrite (proj1 (FiveFaces.bool_true _ _) c).
  unfold notB,sameN. rewrite negb_true_iff,Nat.eqb_neq. tauto.
Qed.

Theorem encounter_law : EncounterLaw.
Proof.
  intros i j. split.
  - intros [z [a b]]. destruct (proj1 (meaning_law z i) a) as [e m].
    destruct (proj1 (meaning_law z j) b) as [_ t].
    split;[exact (proj1 a)|]. split;[exact (proj1 b)|].
    apply (proj1 (exposed i j (proj1 a) (proj1 b))).
    apply existsb_exists. exists (Origins z). split.
    + apply in_map. exact (proj2 (words_law 8 z) e).
    + apply andb_true_iff. rewrite !belongs. auto.
  - intros [p [q ne]]. pose proof (proj2 (exposed i j p q) ne) as t.
    apply existsb_exists in t. destruct t as [v [h e]].
    apply in_map_iff in h. destruct h as [z [<- x]].
    apply andb_true_iff in e. rewrite !belongs in e.
    exists z. split;apply (proj2 (meaning_law _ _));split;
      first [exact (proj1 (words_law 8 z) x)|exact (proj1 e)|exact (proj2 e)].
Qed.

Theorem colors_law : ColorsLaw.
Proof.
  intro f;split.
  - intros p i j [a [b [c d]]] e.
    destruct (proj2 (encounter_law i j) (conj a (conj b d))) as [z [q r]].
    apply c. exact (p z i j q r e).
  - intros q z i j a b e.
    destruct (proj1 (encounter_law i j) (ex_intro _ z (conj a b))) as [p [v d]].
    destruct (Nat.eq_dec i j) as [h|h];[exact h|].
    exfalso. exact (q i j (conj p (conj v (conj h d))) e).
Qed.

Theorem four_names_law : FourNamesLaw.
Proof.
  intros f s i j a b e.
  destruct (Nat.eq_dec i j) as [h|h];[exact h|].
  exfalso. apply (proj1 (colors_law f) s i j);[|exact e].
  change (i<4) in a. change (j<4) in b.
  change (i<8 /\ j<8 /\ i<>j /\ i<>7-j). lia.
Qed.

Lemma full_small a b c d t (p:a<4) (q:b<4) (s:c<4) (r:d<4)
    (w:t<4) (ab:a<>b) (ac:a<>c) (ad:a<>d) (bc:b<>c) (bd:b<>d) (cd:c<>d) :
    a=t \/ b=t \/ c=t \/ d=t.
Proof. lia. Qed.

Theorem saturated_law : SaturatedLaw.
Proof.
  intros f a g b p.
  assert (h:forall i j,i<4 -> j<4 -> i<>j -> f i<>f j).
  { intros i j s t q e. apply q;exact (g _ _ s t e). }
  assert (u:forall i,i<8 -> f i<4) by exact b.
  assert (w:f 0=a \/ f 1=a \/ f 2=a \/ f 3=a).
  { apply full_small;first [apply u;lia|exact p|apply h;lia]. }
  destruct w as [e|[e|[e|e]]].
  - exists 0. split;[change (0<4);lia|exact e].
  - exists 1. split;[change (1<4);lia|exact e].
  - exists 2. split;[change (2<4);lia|exact e].
  - exists 3. split;[change (3<4);lia|exact e].
Qed.

Lemma folded f (p:Safe f) (b:Bounded four f) i (e:i<8) :
    f i=f (Fold i).
Proof.
  destruct (saturated_law _ _ (four_names_law _ p) b (b i e)) as [j [h g]].
  change (j<4) in h.
  assert (d:j=i \/ j=7-i).
  { destruct (Nat.eq_dec j i) as [s|s];[auto|].
    destruct (Nat.eq_dec j (7-i)) as [t|t];[auto|].
    exfalso. apply (proj1 (colors_law f) p j i);[|exact g].
    change (j<8 /\ i<8 /\ j<>i /\ j<>7-i). lia. }
  assert (t:j=Fold i) by (change (j=Nat.min i (7-i));lia).
  rewrite <-t. symmetry;exact g.
Qed.

Theorem four_labels_law : FourLabelsLaw.
Proof.
  intros f b;split.
  - intro p. split;[exact (four_names_law _ p)|].
    intros i e. change (i<8) in e.
    assert (k:Opp i<8) by (change (7-i<8);lia).
    assert (t:Fold i=Fold (Opp i)) by
      (change (Nat.min i (7-i)=Nat.min (7-i) (7-(7-i)));lia).
    exact (eq_trans (folded f p b i e) (eq_trans (f_equal f t) (eq_sym (folded f p b _ k)))).
  - intros [v t]. apply (proj2 (colors_law f)).
    intros i j h eq.
    assert (small:forall a,a<8 -> Fold a<4 /\ f a=f (Fold a)).
    { intros a k. change (Nat.min a (7-a)<4 /\ f a=f (Nat.min a (7-a))).
      destruct (le_dec a (7-a)) as [g|g].
      - rewrite Nat.min_l by lia. split;[lia|reflexivity].
      - rewrite Nat.min_r by lia. split;[lia|exact (t a k)]. }
    change (i<8 /\ j<8 /\ i<>j /\ i<>7-j) in h.
    destruct (small i (proj1 h)) as [x e],(small j (proj1 (proj2 h))) as [y z].
    pose proof (v _ _ x y (eq_trans (eq_sym e) (eq_trans eq z))) as a.
    change (Nat.min i (7-i)=Nat.min j (7-j)) in a. lia.
Qed.

Theorem key_reply_law : KeyReplyLaw.
Proof.
  assert (h:KeyOK=true) by reflexivity.
  unfold KeyOK,belowAll in h. rewrite forallb_forall in h.
  split.
  - intros i a. specialize (h i (proj2 (domain i) a)).
    apply andb_true_iff in h. exact (proj1 (Nat.ltb_lt _ _) (proj1 h)).
  - apply (proj2 (colors_law KeyReply)).
    intros i j [a [b [ne n]]] eq.
    specialize (h i (proj2 (domain i) a)).
    apply andb_true_iff in h. destruct h as [_ t].
    pose proof (proj1 (forallb_forall _ _) t j (proj2 (domain j) b)) as q.
    unfold orB,sameN,notB in q. rewrite !orb_true_iff,!Nat.eqb_eq,negb_true_iff,Nat.eqb_neq in q.
    unfold neN,eqN in *. tauto.
Qed.

Theorem capacity_law : CapacityLaw.
Proof.
  intro n;split.
  - intros [f [b p]]. change (4<=n).
    destruct (le_dec 4 n) as [h|h];[exact h|].
    assert (r:Bounded four f).
    { intros i e. pose proof (b i e) as a. change (f i<n) in a. change (f i<4);lia. }
    destruct (saturated_law _ 3 (four_names_law _ p) r ltac:(change (3<4);lia)) as [i [a t]].
    change (i<4) in a. change (f i=3) in t.
    pose proof (b i ltac:(change (i<8);lia)) as e. change (f i<n) in e;lia.
  - intro h. exists KeyReply. split;[|exact (proj2 key_reply_law)].
    intros i e. exact (Nat.lt_le_trans _ _ _ (proj1 key_reply_law i e) h).
Qed.

Theorem challenge_law : ChallengeLaw.
Proof. split;[apply Permutation_refl|reflexivity]. Qed.

Theorem decision_law : DecisionLaw.
Proof.
  intros r s. unfold Separates,each,orB,notB,sameN,eqB,lit. split.
  - intros p i j a b e. rewrite forallb_forall in p. specialize (p i a).
    rewrite forallb_forall in p. specialize (p j b).
    rewrite orb_true_iff,Nat.eqb_eq,negb_true_iff,Nat.eqb_neq in p. unfold eqN in *. tauto.
  - intro p. rewrite forallb_forall. intros i a. rewrite forallb_forall. intros j b.
    rewrite orb_true_iff,Nat.eqb_eq,negb_true_iff,Nat.eqb_neq.
    destruct (Nat.eq_dec (Questions s i) (Questions s j)) as [e|e];[left;exact (p i j a b e)|right;exact e].
Qed.

Theorem after_law : AfterLaw.
Proof. reflexivity. Qed.

Theorem late_choice_law : LateChoiceLaw.
Proof.
  intros z h. assert (t:In (Origins z) Panels).
  { apply in_map. exact (proj2 (words_law 8 z) h). }
  exact (proj1 (forallb_forall _ _) after_law _ t).
Qed.

Lemma menu_check s (h:In s AllPairsToAsk) : Legal s /\ length s=2.
Proof.
  assert (table:everyRow AllPairsToAsk (fun v=>andB (sameN (total v) two)
    (each v (fun i=>andB (lessB 0 i) (lessB i 8))))=true) by reflexivity.
  pose proof (proj1 (forallb_forall _ _) table s h) as t.
  apply andb_true_iff in t. destruct t as [a b]. split.
  - intros i p. pose proof (proj1 (forallb_forall _ _) b i p) as g.
    unfold andB,lessB in g. rewrite andb_true_iff,!Nat.ltb_lt in g.
    change (1<=i /\ i<=7);lia.
  - apply Nat.eqb_eq in a;exact a.
Qed.

Theorem new_order_law : NewOrderLaw.
Proof.
  intros z h. pose proof (late_choice_law _ h) as p.
  change (LocalCost (Origins z)=true) in p. unfold LocalCost,andB in p.
  rewrite !andb_true_iff in p. destruct p as [_ [_ [_ t]]].
  apply existsb_exists in t. destruct t as [s [e q]].
  destruct (menu_check s e) as [a b].
  exists s. split;[exact a|]. split;[change (length s<=2);lia|exact (proj1 (decision_law _ _) q)].
Qed.

Theorem test_lines_law : TestLinesLaw.
Proof. split;reflexivity. Qed.

Lemma in_lines a (p:1<=a) (q:a<=7) : In a lines.
Proof. unfold lines. cbn. lia. Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros s h. split.
  - intro p. apply (proj2 (decision_law _ _)).
    intros i j hi hj eq.
    pose proof (proj1 (domain _) hi) as v. pose proof (proj1 (domain _) hj) as w.
    destruct (Nat.eq_dec i (Opp j)) as [ne|ne].
    + pose proof (FiveFaces.first_aux 8 _ (proj1 test_lines_law) j w) as step.
      destruct s as [|a s].
      * exfalso. apply (proj1 (colors_law _) p 0 1);[change (0<8 /\ 1<8 /\ 0<>1 /\ 0<>7-1);lia|reflexivity].
      * destruct (h a (or_introl eq_refl)) as [l r].
        pose proof (proj1 (forallb_forall _ _) step a (in_lines a l r)) as d.
        subst i. change (Digit (Rate (Opp j) a)+2*readPanel (Rate (Opp j)) s=
          Digit (Rate j a)+2*readPanel (Rate j) s) in eq.
        change (flipReply (Rate j a) (Rate (Opp j) a)=true) in d.
        destruct (Rate j a),(Rate (Opp j) a);try discriminate.
        all: unfold Digit,choose,one,zero in eq;cbn beta iota in eq;lia.
    + destruct (proj2 (encounter_law _ _) (conj v (conj w ne))) as [z [a b]].
      exact (p z i j a b eq).
  - intros p z i j a b e. exact (proj1 (decision_law _ _) p _ _
       (proj2 (domain _) (proj1 a)) (proj2 (domain _) (proj1 b)) e).
Qed.

Theorem three_needed_law : ThreeNeededLaw.
Proof.
  intros s h ok. pose proof (proj1 (fixed_law s h) ok) as f.
  change (Separates Universe s=true) in f. pose proof (proj2 test_lines_law) as d.
  change (3<=length s). destruct s as [|a s];[discriminate|].
  destruct (h a (or_introl eq_refl)) as [l r].
  pose proof (proj1 (forallb_forall _ _) d a (in_lines a l r)) as g.
  apply andb_true_iff in g. destruct g as [b p]. destruct s as [|c s].
  - change (negb (Separates Universe [a])=true) in b. rewrite f in b;discriminate.
  - destruct (h c (or_intror (or_introl eq_refl))) as [l1 r1].
    pose proof (proj1 (forallb_forall _ _) p c (in_lines c l1 r1)) as x.
    destruct s as [|v s];[|cbn;lia].
    change (negb (Separates Universe [a;c])=true) in x. rewrite f in x;discriminate.
Qed.

Theorem best_law : BestLaw.
Proof. reflexivity. Qed.

Theorem delivery_law : DeliveryLaw.
Proof.
  destruct census_law as [a [b c]].
  unfold DeliveryLaw,both,eqN,SizeTally,Events.
  unfold eqN in a,b,c. rewrite a,b,c. split;reflexivity.
Qed.
