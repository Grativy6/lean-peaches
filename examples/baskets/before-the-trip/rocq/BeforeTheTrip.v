From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces.

Definition Bits := list bool.
Definition Batch := list Bits.
Definition Codes := nat -> Bits.
Definition Judge := Bits -> nat.
Definition Remap := Bits -> Bits.
Definition Lamp := nat -> bool.
Definition allWords (p:Bits->Prop) := forall x, p x.
Definition allCodes (p:Codes->Prop) := forall c, p c.
Definition allJudges (p:Judge->Prop) := forall f, p f.
Definition someJudge (p:Judge->Prop) := exists f, p f.
Definition allRemaps (p:Remap->Prop) := forall f, p f.
Definition allLamps (p:Lamp->Prop) := forall f, p f.
Definition addBit (b:bool) (x:Bits) := b::x.
Definition width (x:Bits) := length x.
Definition cards (v:Batch) := length v.
Definition memberB (z:Bits) (v:Batch) := In z v.
Definition onceB (v:Batch) := NoDup v.
Definition presentB (v:Batch) (p:Bits->bool) := filter p v.
Definition collectB (r:Row) (f:nat->Batch) := flat_map f r.
Definition readQ (r:Row) (f:nat->bool) := map f r.
Definition findId (r:Row) (p:nat->bool) := match find p r with Some i=>S i | None=>0 end.
Definition timesN (x y:nat) := x*y.
Fixpoint tailAt (k:nat) (s:Bits) : Bits :=
  match s,k with [],_=>[] | _::x,0=>x | b::x,S j=>b::tailAt j x end.
Definition atB (x:Bits) (j:nat) := nth j x false.
Fixpoint mismatch (s t:Bits) : nat :=
  match s,t with b::x,c::y=>(if Bool.eqb b c then 0 else 1) + mismatch x y | _,_=>0 end.
Fixpoint surround (s:Bits) (n:nat) {struct s} : Batch :=
  match n,s with 0,_=>[s] | S _,[]=>[] | S k,b::x=>
    map (cons b) (surround x (S k)) ++ map (cons (negb b)) (surround x k) end.
Fixpoint binom (m n:nat) {struct m} : nat :=
  match n,m with 0,_=>1 | S _,0=>0 | S k,S j=>binom j (S k)+binom j k end.
Definition bookA : Bits := [false;false;true;true;true;true;false].
Definition bookD : Bits := [false;true;true;false;true;false;false].
Definition found : Bits := [false;true;true;false;true;true;false].
Definition twentyOne : nat := 21.
Definition twentyFour : nat := 24.
Definition fiftySix : nat := 56.

Definition AtMostOne : Bits -> Bits -> bool :=
fun x z => andB (sameN (width x) (width z)) (lessB (mismatch x z) two)
.

Definition Separated : Row -> Codes -> nat -> nat -> Prop :=
fun u c n d => both (differentKeys u) (both
  (allN (fun i => implies (has i u) (eqN (width (c i)) n)))
  (allN (fun i => allN (fun j => implies (has i u) (implies (has j u)
    (implies (neN i j) (leN d (mismatch (c i) (c j)))))))))
.

Definition KeepOne : Row -> Codes -> Judge -> Prop :=
fun u c f => allN (fun i => allWords (fun z =>
  implies (has i u) (implies (eqB (AtMostOne (c i) z) lit)
    (eqN (f z) (successor i)))))
.

Definition Nearest : Row -> Codes -> Judge :=
fun u c z => findId u (fun j => AtMostOne (c j) z)
.

Definition Wrong : Judge -> nat -> Bits -> bool :=
fun f i z => andB (notB (sameN (f z) zero)) (notB (sameN (f z) (successor i)))
.

Definition WrongSet : Codes -> nat -> nat -> Judge -> Batch :=
fun c i k f => presentB (surround (c i) k) (Wrong f i)
.

Definition Mistakes : Codes -> nat -> nat -> Judge -> nat :=
fun c i k f => cards (WrongSet c i k f)
.

Definition Reach : Bits -> Batch :=
fun y => surround y one
.

Definition Shadows : Row -> Codes -> nat -> nat -> Batch :=
fun u c i k => presentB (collectB u (fun j => Reach (c j)))
   (fun z => sameN (mismatch (c i) z) k)
.

Definition Neighbors : Row -> Codes -> nat -> nat -> nat :=
fun u c i d => countIf u (fun j => sameN (mismatch (c i) (c j)) d)
.

Definition Price : Row -> Codes -> nat -> nat -> nat :=
fun u c i d => timesN d (Neighbors u c i d)
.

Definition MinimumAt : Row -> Codes -> nat -> nat -> nat -> Prop :=
fun u c i k a => both (KeepOne u c (Nearest u c))
  (both (eqN (Mistakes c i k (Nearest u c)) a)
    (allJudges (fun f => implies (KeepOne u c f) (leN a (Mistakes c i k f)))))
.

Definition DeleteOne : Codes -> nat -> Codes :=
fun c a j => tailAt a (c j)
.

Definition Disagrees : Bits -> Bits -> nat -> nat :=
fun x y a => Digit (notB (sameBool (atB x a) (atB y a)))
.

Definition SumOver : Row -> (nat -> nat) -> nat :=
fun r f => mass (mapN f r)
.

Definition DeletionCost : Row -> Codes -> nat -> nat -> nat -> nat :=
fun u c i n d => SumOver (indices n) (fun a =>
  Price u (DeleteOne c a) i (minus d one))
.

Definition Plain : Row -> Codes :=
fun r i => readQ r (fun a => Answer a i)
.

Definition Tagged : Row -> Lamp -> Codes :=
fun r b i => addBit (b i) (Plain r i)
.

Definition CleanGap : nat -> nat -> nat :=
fun i j => choose (sameN i j) zero (choose (sameN i (Opp j)) eight four)
.

Definition ShortGap : nat -> nat -> nat -> nat :=
fun h i j => minus (CleanGap i j) (Digit (notB (sameBool (Answer h i) (Answer h j))))
.

Definition StepOK : nat -> nat -> nat -> bool :=
fun h i j => orB (sameN i j) (sameN (ShortGap h i j) three)
.

Definition Walk : nat -> nat -> bool :=
fun h i => anyBelow eight (fun a => anyBelow eight (fun j =>
  andB (StepOK h zero a) (andB (StepOK h a j) (StepOK h j i))))
.

Definition Stats : nat -> nat -> bool :=
fun h i => andB (sameN (countIf Universe (fun j => sameN (ShortGap h i j) three)) three)
   (sameN (countIf Universe (fun j => sameN (CleanGap i j) four)) six)
.

Definition MatchLamp : nat -> Lamp -> Prop :=
fun h b => allN (fun i => implies (ltN i eight)
  (eqB (sameBool (b i) (Answer h i)) (sameBool (b zero) (Answer h zero))))
.

Definition Trade : Row -> nat -> nat -> nat -> nat -> Prop :=
fun r i k a m => both (MinimumAt Universe (Plain r) i k a)
  (eqN (cards (surround (Plain r i) k)) m)
.

Definition Late : Remap -> Judge -> Judge :=
fun g f z => f (g z)
.

Definition Recheck : Remap :=
fun z => addBit (notB (sameBool (atB z four)
  (notB (sameBool (atB z two) (atB z one))))) z
.

Definition Protected : Codes :=
Plain (push one sample)
.

Definition Counter : Bits -> nat :=
Nearest Universe Protected
.

Definition StopTwo : Row -> Codes -> Judge -> Prop :=
fun u c f => allN (fun i => allWords (fun z => implies (has i u)
    (implies (memberB z (surround (c i) two)) (eqN (f z) zero))))
.

Definition Possible : Row -> Codes -> Prop :=
fun u c => someJudge (fun f => both (KeepOne u c f) (StopTwo u c f))
.

Definition SymmetricLaw : Prop :=
allWords (fun x => allWords (fun y =>
  eqN (mismatch x y) (mismatch y x)))
.

Definition TriangleLaw : Prop :=
allWords (fun x => allWords (fun y => allWords (fun z =>
  implies (eqN (width x) (width y)) (implies (eqN (width y) (width z))
    (leN (mismatch x z) (addN (mismatch x y) (mismatch y z)))))))
.

Definition LayerLaw : Prop :=
allWords (fun x => allN (fun k => allWords (fun z =>
  iffP (memberB z (surround x k)) (both (eqN (width z) (width x)) (eqN (mismatch x z) k)))))
.

Definition LayerSizeLaw : Prop :=
allWords (fun x => allN (fun k =>
  both (onceB (surround x k)) (eqN (cards (surround x k)) (binom (width x) k))))
.

Definition DisjointLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i => allN (fun j => allWords (fun z =>
  implies (Separated u c n d) (implies (leN three d) (implies (has i u) (implies (has j u)
  (implies (eqB (AtMostOne (c i) z) lit) (implies (eqB (AtMostOne (c j) z) lit) (eqN i j)))))))))))))
.

Definition RecoveryLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d =>
  implies (Separated u c n d) (implies (leN three d) (KeepOne u c (Nearest u c)))))))
.

Definition WarningLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i => allWords (fun z =>
  implies (Separated u c n d) (implies (has i u) (implies (eqN (width z) n)
  (implies (leN two (mismatch (c i) z)) (implies (ltN (successor (mismatch (c i) z)) d)
    (eqN (Nearest u c z) zero)))))))))))
.

Definition ShadowLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun k => allN (fun i =>
  implies (Separated u c n (successor k)) (implies (leN two k) (implies (has i u)
   (both (onceB (Shadows u c i k)) (eqN (cards (Shadows u c i k)) (Price u c i (successor k)))))))))))
.

Definition ForcedLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun k => allN (fun i => allWords (fun z =>
  implies (Separated u c n (successor k)) (implies (leN two k) (implies (has i u)
  (iffP (memberB z (Shadows u c i k)) (allJudges (fun f => implies (KeepOne u c f)
      (memberB z (WrongSet c i k f)))))))))))))
.

Definition MinimumLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun k => allN (fun i =>
  implies (Separated u c n (successor k)) (implies (leN two k) (implies (has i u)
    (MinimumAt u c i k (Price u c i (successor k))))))))))
.

Definition DeletionLaw : Prop :=
allWords (fun x => allWords (fun y => allN (fun a =>
  implies (eqN (width x) (width y)) (implies (ltN a (width x))
    (eqN (addN (mismatch (tailAt a x) (tailAt a y)) (Disagrees x y a)) (mismatch x y))))))
.

Definition SumLaw : Prop :=
allWords (fun x => allWords (fun y =>
  implies (eqN (width x) (width y)) (eqN (SumOver (indices (width x)) (Disagrees x y)) (mismatch x y))))
.

Definition PunctureLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun a =>
  implies (Separated u c n d) (implies (ltN a n)
    (Separated u (DeleteOne c a) (minus n one) (minus d one))))))))
.

Definition SplitCostLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i =>
  implies (Separated u c n d) (implies (leN four d) (implies (has i u)
    (eqN (DeletionCost u c i n d) (timesN (minus d one) (Price u c i d))))))))))
.

Definition MarkedLaw : Prop :=
allN (fun m => allN (fun k =>
  eqN (timesN (successor m) (binom m k)) (timesN (successor k) (binom (successor m) (successor k)))))
.

Definition AverageLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n => allN (fun d => allN (fun i =>
  implies (Separated u c n d) (implies (leN four d) (implies (has i u) (implies (leN d n)
    (eqN (timesN (DeletionCost u c i n d) (binom n (minus d one)))
      (timesN (timesN n (binom (minus n one) (minus d two))) (Price u c i d)))))))))))
.

Definition LinkLaw : Prop :=
allRows (fun r => allN (fun i => allN (fun j =>
  eqN (mismatch (Plain r i) (Plain r j)) (Distance r i j))))
.

Definition RepairedLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allN (fun j =>
  implies (Missing r h) (implies (ltN i eight) (implies (ltN j eight)
  (both (eqN (mismatch (Plain (push h r) i) (Plain (push h r) j)) (CleanGap i j))
    (eqN (mismatch (Plain r i) (Plain r j)) (ShortGap h i j)))))))))
.

Definition WalkLaw : Prop :=
eqB (belowAll eight (fun h => belowAll eight (Walk h))) lit
.

Definition ProfileLaw : Prop :=
eqB (belowAll sixteen (fun h => belowAll eight (Stats h))) lit
.

Definition SafetyLaw : Prop :=
allRows (fun r => allN (fun h =>
  implies (SheetOK r) (implies (Missing r h)
   (both (Separated Universe (Plain r) seven three) (Separated Universe (Plain (push h r)) eight four)))))
.

Definition UniqueBitLaw : Prop :=
allRows (fun r => allN (fun h => allLamps (fun b =>
  implies (SheetOK r) (implies (Missing r h)
    (iffP (Separated Universe (Tagged r b) eight four) (MatchLamp h b))))))
.

Definition OppositesLaw : Prop :=
allRows (fun r => allN (fun h => allLamps (fun b => allN (fun i =>
  implies (SheetOK r) (implies (Missing r h)
   (implies (Separated Universe (Tagged r b) eight four) (implies (ltN i eight)
       (eqB (b (Opp i)) (notB (b i))))))))))
.

Definition InvoicePriceLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight)
  (both (eqN (Price Universe (Plain r) i three) nine)
        (eqN (Price Universe (Plain (push h r)) i four) twentyFour)))))))
.

Definition SevenLaw : Prop :=
allRows (fun r => allN (fun i =>
  implies (SheetOK r) (implies (ltN i eight)
    (Trade r i two nine twentyOne))))
.

Definition EightLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight)
    (Trade (push h r) i three twentyFour fiftySix))))))
.

Definition FractionLaw : Prop :=
both (eqN (timesN seven nine) (timesN three twentyOne))
     (eqN (timesN seven twentyFour) (timesN three fiftySix))
.

Definition LateLaw : Prop :=
allRows (fun r => allN (fun i => allRemaps (fun g => allJudges (fun f =>
  implies (SheetOK r) (implies (ltN i eight) (implies (KeepOne Universe (Plain r) (Late g f))
    (leN nine (Mistakes (Plain r) i two (Late g f)))))))))
.

Definition AllDoublesLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allWords (fun z =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight)
   (implies (memberB z (surround (Plain (push h r) i) two))
    (eqN (Nearest Universe (Plain (push h r)) z) zero))))))))
.

Definition ExampleLaw : Prop :=
both (both (eqN (mismatch bookA found) two) (eqN (mismatch bookD found) one))
   (both (eqN (Nearest Universe (Plain sample) found) four)
     (both (eqN (Counter (addBit off found)) zero) (eqN (Counter (Recheck found)) four)))
.

Definition CollisionLaw : Prop :=
allRemaps (fun g => allJudges (fun f =>
  implies (KeepOne Universe (Plain sample) (Late g f))
   (both (memberB found (surround (Plain sample zero) two))
      (eqN (Late g f found) four))))
.

Definition EveryDropLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allN (fun a =>
  implies (SheetOK r) (implies (Missing r h) (implies (ltN i eight) (implies (ltN a eight)
   (MinimumAt Universe (DeleteOne (Plain (push h r)) a) i two nine))))))))
.

Definition ProtectionLaw : Prop :=
allRows (fun u => allCodes (fun c => allN (fun n =>
  implies (Separated u c n three) (iffP (Possible u c) (Separated u c n four)))))
.

Definition SignalLaw : Prop :=
allRows (fun r => allN (fun h => allLamps (fun b =>
  implies (SheetOK r) (implies (Missing r h)
    (iffP (Possible Universe (Tagged r b)) (MatchLamp h b))))))
.

Definition RefusalLaw : Prop :=
allRows (fun r => allRemaps (fun g => allJudges (fun f =>
  implies (SheetOK r) (implies (KeepOne Universe (Plain r) (Late g f))
  (deny (StopTwo Universe (Plain r) (Late g f)))))))
.

Lemma first_aux (x:Bits) : mismatch x x=0.
Proof. induction x as [|b x h];[reflexivity|destruct b;cbn;lia]. Qed.

Theorem symmetric_law : SymmetricLaw.
Proof.
  intros x y. unfold eqN. revert y. induction x as [|a x ih];intros [|b y];try reflexivity.
  destruct a,b;cbn;rewrite ih;reflexivity.
Qed.

Theorem triangle_law : TriangleLaw.
Proof.
  intros x y z. unfold implies,eqN,width,leN,addN. revert y z.
  induction x as [|a x ih];intros [|b y] [|c z] s t;cbn in *;try discriminate;try lia.
  specialize (ih y z (Nat.succ_inj _ _ s) (Nat.succ_inj _ _ t)).
  destruct a,b,c;cbn;lia.
Qed.

Lemma zero_aux (x z:Bits) (p:length z=length x) (h:mismatch x z=0) : z=x.
Proof.
  revert z p h. induction x as [|a x ih];intros [|b z] p h;cbn in *;try congruence.
  destruct a,b;cbn in h;try discriminate;f_equal;apply ih;lia.
Qed.

Lemma included b c (s:Bits) (v:Batch) :
  In (b::s) (map (cons c) v) <-> c=b /\ In s v.
Proof.
  rewrite in_map_iff. split.
  - intros [u [e h]]. inversion e;subst;auto.
  - intros [-> h]. exists s;auto.
Qed.

Theorem layer_law : LayerLaw.
Proof.
  intros x k z. unfold iffP,memberB,both,eqN,width. revert k z.
  induction x as [|a x ih];intros [|k] z.
  - destruct z;cbn;intuition congruence.
  - destruct z;cbn;intuition congruence.
  - cbn [surround In]. split.
    + intros [<-|[]]. split;[reflexivity|apply first_aux].
    + intros [s h]. left;symmetry;exact (zero_aux _ _ s h).
  - destruct z as [|b z].
    + cbn [surround]. rewrite in_app_iff,!in_map_iff. split.
      * intros [[v [e _]]|[v [e _]]];discriminate.
      * cbn. intuition discriminate.
    + cbn [surround]. rewrite in_app_iff,!included,!ih.
      destruct a,b;cbn;intuition (try discriminate;try lia).
Qed.

Lemma cons_unique (b:bool) (t:Batch) (h:NoDup t) : NoDup (map (cons b) t).
Proof.
  induction h;cbn;constructor;auto. rewrite included. tauto.
Qed.

Theorem layer_size_law : LayerSizeLaw.
Proof.
  intros x k. unfold both,onceB,eqN,cards,width. revert k.
  induction x as [|a x ih];intros [|k];cbn [surround length binom];try (split;[repeat constructor;auto|reflexivity]).
  split.
  - apply NoDup_app;try (apply cons_unique;apply ih).
    intros b p q. apply in_map_iff in p,q. destruct p as [t [<- _]], q as [v [e _]].
    destruct a;discriminate.
  - rewrite length_app,!length_map,!(proj2 (ih _)). reflexivity.
Qed.

Lemma near_iff (x z:Bits) :
  AtMostOne x z=true <-> length x=length z /\ mismatch x z<=1.
Proof.
  unfold AtMostOne,width,two,andB,sameN,lessB. rewrite andb_true_iff,Nat.eqb_eq,Nat.ltb_lt. lia.
Qed.

Theorem disjoint_law : DisjointLaw.
Proof.
  intros u c n d i j z p b hi hj zi zj.
  destruct (proj1 (near_iff _ _) zi) as [a r], (proj1 (near_iff _ _) zj) as [e s].
  pose proof (triangle_law (c i) z (c j) a (eq_sym e)) as t.
  pose proof (symmetric_law z (c j)) as w.
  destruct (Nat.eq_dec i j) as [g|g];[exact g|].
  pose proof (proj2 (proj2 p) i j hi hj g) as v.
  unfold eqN,leN,addN,three in *;lia.
Qed.

Lemma seen u c z j (h:Nearest u c z=S j) : In j u /\ AtMostOne (c j) z=true.
Proof.
  unfold Nearest,findId in h. destruct (find _ u) as [i|] eqn:e;[|discriminate].
  inversion h;subst. now apply find_some in e.
Qed.

Theorem recovery_law : RecoveryLaw.
Proof.
  intros u c n d p b i z hi h. unfold eqN,Nearest,findId,successor.
  destruct (find (fun j=>AtMostOne (c j) z) u) as [j|] eqn:e.
  - apply find_some in e. destruct e as [hj g].
    pose proof (disjoint_law u c n d j i z p b hj hi g h) as t. unfold eqN in t. subst j. reflexivity.
  - pose proof (find_none _ _ e i hi) as t. unfold eqB,lit in h. congruence.
Qed.

Theorem warning_law : WarningLaw.
Proof.
  intros u c n d i z p hi hz a b. change (Nearest u c z=0).
  destruct (Nearest u c z) as [|j] eqn:e;[reflexivity|].
  destruct (seen u c z j e) as [hj t]. destruct (proj1 (near_iff _ _) t) as [ej l].
  pose proof (proj1 (proj2 p) i hi) as vi.
  pose proof (triangle_law (c i) z (c j) (eq_trans vi (eq_sym hz)) (eq_sym ej)) as r.
  pose proof (symmetric_law z (c j)) as w.
  unfold eqN,leN,ltN,two,successor,addN in *.
  assert (ne:i<>j) by (intro q;subst j;lia).
  pose proof (proj2 (proj2 p) i j hi hj ne) as sep. unfold leN in sep. lia.
Qed.

Lemma filtered (b:bool) (v:Batch) (p:Bits->bool) :
  length (filter p (map (cons b) v))=length (filter (fun z=>p (b::z)) v).
Proof.
  induction v as [|x s ih];[reflexivity|]. cbn. destruct (p (b::x));cbn;congruence.
Qed.

Lemma one_closer (x y:Bits) (s:length x=length y) :
  length (filter (fun z=>S (mismatch x z)=?mismatch x y) (surround y 1))=
    mismatch x y.
Proof.
  revert y s. induction x as [|a x ih];intros [|b y] s;try discriminate;try reflexivity.
  specialize (ih y (Nat.succ_inj _ _ s)).
  assert (hy:surround y 0=[y]) by (destruct y;reflexivity).
  cbn [surround]. rewrite hy. cbn [map].
  rewrite filter_app,length_app,filtered.
  destruct a,b;cbn [mismatch Bool.eqb negb Nat.add];cbn [filter mismatch Bool.eqb Nat.add].
  all: try rewrite Nat.eqb_refl.
  all: try rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l (mismatch x y))).
  all: try rewrite (proj2 (Nat.eqb_neq (S (S (mismatch x y))) (mismatch x y)) ltac:(lia)).
  all: cbn [length]; first [rewrite Nat.add_0_r; exact ih | rewrite Nat.add_1_r;f_equal;exact ih].
Qed.

Lemma from_one x y (s:length x=length y) k (g:2<=k) (p:x=y \/ S k<=mismatch x y) :
  length (filter (fun z=>sameN (mismatch x z) k) (Reach y))=
    if mismatch x y=?S k then S k else 0.
Proof.
  unfold sameN,Reach,one. destruct (Nat.eq_dec (mismatch x y) (S k)) as [e|e].
  - rewrite e,Nat.eqb_refl. pose proof (one_closer x y s) as t. rewrite e in t. exact t.
  - rewrite (proj2 (Nat.eqb_neq _ _) e).
    destruct (filter _ _) as [|v u] eqn:eq;[reflexivity|].
    assert (h:In v (filter (fun z=>mismatch x z=?k) (surround y 1))) by (rewrite eq;left;reflexivity).
    apply filter_In in h. destruct h as [h b]. apply Nat.eqb_eq in b.
    destruct (proj1 (layer_law y 1 v) h) as [len m].
    pose proof (triangle_law x v y (eq_trans s (eq_sym len)) len) as r.
    pose proof (symmetric_law v y) as w.
    unfold eqN,leN,addN in *;destruct p as [->|a];lia.
Qed.

Lemma inside x z (p:In z (Reach x)) : length z=length x /\ mismatch x z=1.
Proof. exact (proj1 (layer_law _ _ _) p). Qed.

Lemma touch x z (p:In z (Reach x)) : AtMostOne x z=true.
Proof. destruct (inside x z p). apply near_iff;lia. Qed.

Lemma independent u c n d (p:Separated u c n d) (q:3<=d) v (nd:NoDup v) (sub:incl v u) :
  NoDup (flat_map (fun j=>Reach (c j)) v).
Proof.
  induction nd as [|j v a b ih];[constructor|].
  assert (s:incl v u) by (intros k hk;apply sub;right;exact hk).
  cbn [flat_map]. apply NoDup_app.
  - exact (proj1 (layer_size_law _ _)).
  - apply ih;exact s.
  - intros z w h. apply in_flat_map in h. destruct h as [k [hk t]].
    assert (hj:In j u) by (apply sub;left;reflexivity).
    pose proof (disjoint_law _ _ _ _ j k z p q hj (s k hk) (touch _ _ w) (touch _ _ t)) as e.
    unfold eqN in e. subst k. contradiction.
Qed.

Lemma amount u c n k i (p:Separated u c n (S k)) (q:2<=k) (hi:In i u)
    v (sub:incl v u) : cards (Shadows v c i k)=Price v c i (S k).
Proof.
  induction v as [|j v ih].
  - change (0=S k*0). lia.
  - assert (hj:In j u) by (apply sub;left;reflexivity).
    assert (s:incl v u) by (intros t h;apply sub;right;exact h).
    specialize (ih s).
    assert (e:length (c i)=length (c j)) by exact
        (eq_trans (proj1 (proj2 p) i hi) (eq_sym (proj1 (proj2 p) j hj))).
    assert (w:c i=c j \/ S k<=mismatch (c i) (c j)).
    { destruct (Nat.eq_dec i j) as [->|a];[auto|right;exact (proj2 (proj2 p) i j hi hj a)]. }
    pose proof (from_one _ _ e k q w) as f.
    unfold Shadows,cards,presentB,collectB,Price,timesN,Neighbors,countIf in ih |- *.
    cbn [flat_map]. rewrite filter_app,length_app,ih,f.
    cbn [filter]. unfold sameN. destruct (mismatch (c i) (c j)=?S k);cbn [length];lia.
Qed.

Theorem shadow_law : ShadowLaw.
Proof.
  intros u c n k i p b hi. change (2<=k) in b.
  split.
  - apply NoDup_filter. exact (independent _ _ _ _ p (le_n_S _ _ b) u (proj1 p) (incl_refl u)).
  - exact (amount _ _ _ _ _ p b hi u (incl_refl u)).
Qed.

Lemma bad_iff f i z : Wrong f i z=true <-> f z<>0 /\ f z<>S i.
Proof.
  unfold Wrong,andB,notB,sameN,zero,successor. rewrite andb_true_iff,!negb_true_iff,!Nat.eqb_neq;lia.
Qed.

Lemma shadow_spec u c i k z :
  In z (Shadows u c i k) <-> (exists j,In j u /\ In z (Reach (c j))) /\ mismatch (c i) z=k.
Proof.
  unfold Shadows,presentB,collectB,sameN. rewrite filter_In,in_flat_map,Nat.eqb_eq;tauto.
Qed.

Lemma bad_spec f c i k z :
  In z (WrongSet c i k f) <-> (length z=length (c i) /\ mismatch (c i) z=k) /\
    (f z<>0 /\ f z<>S i).
Proof.
  unfold WrongSet,presentB. rewrite filter_In,bad_iff.
  split;intros [h b];split;try exact b.
  - exact (proj1 (layer_law _ _ _) h).
  - exact (proj2 (layer_law _ _ _) h).
Qed.

Lemma subset_bad u c n k i f (p:Separated u c n (S k)) (q:2<=k) (hi:In i u)
    (r:KeepOne u c f) : incl (Shadows u c i k) (WrongSet c i k f).
Proof.
  intros z h. apply shadow_spec in h. destruct h as [[j [hj w]] d].
  assert (e:f z=S j) by exact (r j z hj (touch _ _ w)).
  destruct (inside _ _ w) as [a b].
  assert (t:length (c j)=n) by exact (proj1 (proj2 p) _ hj).
  assert (s:length (c i)=n) by exact (proj1 (proj2 p) _ hi).
  assert (ne:i<>j) by (intro g;subst j;lia).
  apply bad_spec. lia.
Qed.

Lemma subset_shadow u c n k i (p:Separated u c n (S k)) (hi:In i u) :
  incl (WrongSet c i k (Nearest u c)) (Shadows u c i k).
Proof.
  intros z h. apply bad_spec in h. destruct h as [[a d] [b f]].
  apply shadow_spec;split;[|exact d].
  destruct (Nearest u c z) as [|j] eqn:e;[contradiction|].
  destruct (seen u c z j e) as [hj w]. destruct (proj1 (near_iff _ _) w) as [eq t].
  assert (ne:i<>j) by lia.
  assert (g:S k<=mismatch (c i) (c j)) by exact (proj2 (proj2 p) i j hi hj ne).
  pose proof (triangle_law _ _ _ (eq_sym a) (eq_sym eq)) as r.
  pose proof (symmetric_law z (c j)) as s. unfold eqN,leN,addN in *.
  exists j. split;[exact hj|]. apply (proj2 (layer_law (c j) 1 z)). unfold both,eqN,width. lia.
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros u c n k i z p q hi. split.
  - intros s f r. exact (subset_bad _ _ _ _ _ _ p q hi r z s).
  - intro s. exact (subset_shadow _ _ _ _ _ p hi z
      (s _ (recovery_law _ _ _ _ p (le_n_S _ _ q)))).
Qed.

Theorem minimum_law : MinimumLaw.
Proof.
  intros u c n k i p q hi.
  destruct (shadow_law _ _ _ _ _ p q hi) as [nd len].
  pose proof (recovery_law _ _ _ _ p (le_n_S _ _ q)) as near.
  assert (lower:forall f,KeepOne u c f -> Price u c i (S k)<=Mistakes c i k f).
  { intros f s. unfold eqN,successor in len. rewrite <-len.
    exact (NoDup_incl_length nd (subset_bad _ _ _ _ _ _ p q hi s)). }
  split;[exact near|]. split;[|exact lower]. apply Nat.le_antisymm;[|exact (lower _ near)].
  assert (nn:NoDup (WrongSet c i k (Nearest u c))) by
    (apply NoDup_filter;exact (proj1 (layer_size_law _ _))).
  unfold eqN in len. rewrite <-len.
  exact (NoDup_incl_length nn (subset_shadow _ _ _ _ _ p hi)).
Qed.

Lemma lost a x (b:a<length x) : length (tailAt a x)=length x-1.
Proof.
  revert a b. induction x as [|e x ih];intros [|a] b;cbn in *;try lia.
  rewrite ih;lia.
Qed.

Theorem deletion_law : DeletionLaw.
Proof.
  intros x y a e b. unfold eqN,width,ltN,addN in *. revert y a e b.
  induction x as [|p x ih];intros [|q y] [|a] e b;cbn in e,b;try lia.
  - destruct p,q;unfold Disagrees,Digit,choose,atB,sameBool,notB,one,zero;cbn;lia.
  - specialize (ih y a ltac:(lia) ltac:(lia)).
    change ((if Bool.eqb p q then 0 else 1)+mismatch (tailAt a x) (tailAt a y)+
      Disagrees x y a=(if Bool.eqb p q then 0 else 1)+mismatch x y). lia.
Qed.

Theorem sum_law : SumLaw.
Proof.
  intros x y e. unfold eqN,width in *. unfold SumOver,indices,mapN.
  revert y e. induction x as [|p x ih];intros [|q y] e;try discriminate;try reflexivity.
  cbn [length seq]. rewrite <-seq_shift. cbn [map mass]. rewrite map_map.
  change (Disagrees (p::x) (q::y) 0 + mass (map (Disagrees x y) (seq 0 (length x)))=
    mismatch (p::x) (q::y)). rewrite ih by (cbn in e;lia).
  destruct p,q;reflexivity.
Qed.

Theorem puncture_law : PunctureLaw.
Proof.
  intros u c n d a p b. change (a<n) in b. split;[exact (proj1 p)|split].
  - intros i hi. assert (e:length (c i)=n) by exact (proj1 (proj2 p) i hi).
    change (length (tailAt a (c i))=n-1). rewrite lost;lia.
  - intros i j hi hj ne. assert (s:length (c i)=n) by exact (proj1 (proj2 p) i hi).
    assert (t:length (c j)=n) by exact (proj1 (proj2 p) j hj).
    pose proof (proj2 (proj2 p) i j hi hj ne) as dist.
    pose proof (deletion_law (c i) (c j) a (eq_trans s (eq_sym t))
      ltac:(unfold ltN,width;lia)) as l.
    assert (z:Disagrees (c i) (c j) a<=1).
    { unfold Disagrees,Digit,choose,one,zero. destruct (notB _);lia. }
    unfold eqN,addN,leN,minus,one,DeleteOne in *. lia.
Qed.

Lemma sum_equal v f g (h:forall a,In a v -> f a=g a) : SumOver v f=SumOver v g.
Proof. unfold SumOver,mapN. f_equal. apply map_ext_in. exact h. Qed.

Lemma sum_add v f g :
  SumOver v (fun a=>f a+g a)=SumOver v f+SumOver v g.
Proof. unfold SumOver,mapN. induction v;cbn;lia. Qed.

Lemma sum_zero v : SumOver v (fun _=>0)=0.
Proof. unfold SumOver,mapN. induction v;cbn;lia. Qed.

Lemma sum_scale v f d : SumOver v (fun a=>d*f a)=d*SumOver v f.
Proof. unfold SumOver,mapN. induction v;cbn;nia. Qed.

Lemma singleton_cost n d (hd:4<=d) x y (s:length x=n) (t:length y=n)
    (h:x=y \/ d<=mismatch x y) :
    SumOver (indices n) (fun a=>
      if mismatch (tailAt a x) (tailAt a y)=?d-1 then 1 else 0)=
      if mismatch x y=?d then d else 0.
Proof.
  destruct (Nat.eq_dec (mismatch x y) d) as [e|e].
  - rewrite (proj2 (Nat.eqb_eq _ _) e).
    assert (f:SumOver (indices n) (Disagrees x y)=d).
    { rewrite <-s. exact (eq_trans (sum_law x y (eq_trans s (eq_sym t))) e). }
    refine (eq_trans _ f). apply sum_equal. intros a ha. apply in_seq in ha.
    pose proof (deletion_law x y a (eq_trans s (eq_sym t)) ltac:(unfold ltN,width;lia)) as l.
    unfold eqN,addN,Disagrees,Digit,choose,one,zero in *.
    destruct (notB _) eqn:z;destruct (mismatch _ _ =? d-1) eqn:a1;
      [|apply Nat.eqb_neq in a1|apply Nat.eqb_eq in a1|];lia.
  - rewrite (proj2 (Nat.eqb_neq _ _) e). refine (eq_trans _ (sum_zero (indices n))).
    apply sum_equal. intros a ha. apply in_seq in ha.
    pose proof (deletion_law x y a (eq_trans s (eq_sym t)) ltac:(unfold ltN,width;lia)) as l.
    assert (j:Disagrees x y a<=1).
    { unfold Disagrees,Digit,choose,one,zero. destruct (notB _);lia. }
    destruct (mismatch _ _ =? d-1) eqn:a1;[|reflexivity].
    apply Nat.eqb_eq in a1. unfold eqN,addN in l. destruct h as [->|h];[rewrite (first_aux y) in l|];lia.
Qed.

Lemma charge u c i n d (p:Separated u c n d) (hd:4<=d) (hi:In i u)
    v (sub:incl v u) :
    SumOver (indices n) (fun a=>Neighbors v (DeleteOne c a) i (d-1))=
      Price v c i d.
Proof.
  induction v as [|j v ih].
  - exact (eq_trans (sum_zero (indices n)) (eq_sym (Nat.mul_0_r d))).
  - assert (hj:In j u) by (apply sub;left;reflexivity).
    assert (h:c i=c j \/ d<=mismatch (c i) (c j)).
    { destruct (Nat.eq_dec i j) as [->|a];[auto|right;exact (proj2 (proj2 p) i j hi hj a)]. }
    assert (s:incl v u) by (intros k e;apply sub;right;exact e).
    specialize (ih s).
    pose proof (singleton_cost n d hd (c i) (c j) (proj1 (proj2 p) i hi)
      (proj1 (proj2 p) j hj) h) as w.
    pose (f:=fun a=>if mismatch (tailAt a (c i)) (tailAt a (c j))=?d-1 then 1 else 0).
    pose (g:=fun a=>Neighbors v (DeleteOne c a) i (d-1)).
    assert (prep:forall a,In a (indices n) ->
      Neighbors (j::v) (DeleteOne c a) i (d-1)=f a+g a).
    { intros a _. unfold f,g,Neighbors,DeleteOne,countIf,sameN. cbn [filter].
      destruct (mismatch _ _ =? d-1);reflexivity. }
    rewrite (sum_equal _ _ _ prep),sum_add. unfold f,g. rewrite w,ih.
    unfold Price,Neighbors,timesN,countIf,sameN. cbn [filter].
    destruct (mismatch (c i) (c j)=?d);cbn [length];nia.
Qed.

Theorem split_cost_law : SplitCostLaw.
Proof.
  intros u c n d i p h hi. unfold DeletionCost,Price,timesN. rewrite sum_scale.
  exact (f_equal (fun x=>(d-1)*x) (charge _ _ _ _ _ p h hi u (incl_refl u))).
Qed.

Lemma first_col m : binom m 0=1 /\ binom m 1=m.
Proof. induction m;cbn [binom];lia. Qed.

Theorem marked_law : MarkedLaw.
Proof.
  intros m k. change (S m * binom m k=S k * binom (S m) (S k)). revert k.
  induction m as [|m ih];intros [|k].
  - reflexivity.
  - cbn;lia.
  - rewrite (proj1 (first_col _)),(proj2 (first_col _)). lia.
  - pose proof (ih k) as a. pose proof (ih (S k)) as b.
    assert (e:forall x y,binom (S x) (S y)=binom x (S y)+binom x y) by reflexivity.
    rewrite (e m k),(e (S m) (S k)). rewrite (e m k) in a |- *. nia.
Qed.

Theorem average_law : AverageLaw.
Proof.
  intros u c n d i p h hi g. pose proof (split_cost_law u c n d i p h hi) as t.
  pose proof (marked_law (n-1) (d-2)) as a.
  unfold eqN,leN,four,minus,two,one,successor,timesN in *.
  replace (S (n-1)) with n in a by lia. replace (S (d-2)) with (d-1) in a by lia.
  rewrite t,a. nia.
Qed.

Lemma word_step b e x y :
    mismatch (b::x) (e::y)=Digit (notB (sameBool b e))+mismatch x y.
Proof. destruct b,e;reflexivity. Qed.

Theorem link_law : LinkLaw.
Proof.
  intros r i j. unfold eqN. induction r as [|a r ih];[reflexivity|].
  change (mismatch (Answer a i::Plain r i) (Answer a j::Plain r j)=Distance (a::r) i j).
  rewrite word_step,ih. unfold Distance,countIf.
  cbn [filter]. destruct (notB (sameBool (Answer a i) (Answer a j)));reflexivity.
Qed.

Theorem repaired_law : RepairedLaw.
Proof.
  intros r h i j p q g.
  assert (e:mismatch (Plain (h::r) i) (Plain (h::r) j)=CleanGap i j) by
    exact (eq_trans (link_law (h::r) i j) (round_law _ _ _ _ p q g)).
  split;[exact e|].
  change (mismatch (Answer h i::Plain r i) (Answer h j::Plain r j)=CleanGap i j) in e.
  rewrite word_step in e. unfold eqN,ShortGap,minus. lia.
Qed.

Theorem walk_law : WalkLaw.
Proof. reflexivity. Qed.

Theorem profile_law : ProfileLaw.
Proof. reflexivity. Qed.

Lemma row_length r i : length (Plain r i)=length r.
Proof. apply length_map. Qed.

Lemma clean_four i j (ne:i<>j) : 4<=CleanGap i j.
Proof.
  unfold CleanGap,choose,sameN,four,eight. rewrite (proj2 (Nat.eqb_neq _ _) ne).
  destruct (i=?Opp j);lia.
Qed.

Theorem safety_law : SafetyLaw.
Proof.
  intros r h s p.
  assert (w:length r=7) by exact (proj1 s).
  assert (nd:NoDup Universe) by apply seq_NoDup.
  split;split;try exact nd;split.
  - intros i _. exact (eq_trans (row_length r i) w).
  - intros i j hi hj ne. apply in_seq in hi,hj.
    assert (t:i<8) by (unfold eight,zero in *;lia).
    assert (u:j<8) by (unfold eight,zero in *;lia).
    pose proof (proj2 (repaired_law r h i j p t u)) as eq.
    pose proof (clean_four i j ne) as a.
    change (3<=mismatch (Plain r i) (Plain r j)).
    unfold eqN,ShortGap,minus,Digit,choose,one,zero in eq. destruct (notB _) in eq;lia.
  - intros i _. change (length (Plain (h::r) i)=8). rewrite row_length. cbn. lia.
  - intros i j hi hj ne. apply in_seq in hi,hj.
    assert (t:i<8) by (unfold eight,zero in *;lia).
    assert (u:j<8) by (unfold eight,zero in *;lia).
    pose proof (proj1 (repaired_law r h i j p t u)) as eq.
    exact (eq_ind_r (fun n=>4<=n) (clean_four i j ne) eq).
Qed.

Lemma any_aux p (h:anyBelow eight p=true) : exists i,i<8 /\ p i=true.
Proof.
  apply existsb_exists in h. destruct h as [i [a b]]. apply in_seq in a.
  exists i. split;[unfold eight,zero in *;lia|exact b].
Qed.

Lemma follow h (v:h<8) (b:Lamp)
    (step:forall i j,i<8 -> j<8 -> StepOK h i j=true ->
      sameBool (b i) (Answer h i)=sameBool (b j) (Answer h j)) : MatchLamp h b.
Proof.
  intros i hi.
  pose proof (FiveFaces.first_aux 8 (Walk h) (FiveFaces.first_aux 8 (fun t=>belowAll eight (Walk t))
    walk_law h v) i hi) as w.
  unfold Walk in w.
  destruct (any_aux _ w) as [a [ha wa]].
  destruct (any_aux _ wa) as [j [hj g]].
  unfold andB in g. rewrite !andb_true_iff in g. destruct g as [g1 [g2 g3]].
  symmetry. exact (eq_trans (step 0 a ltac:(lia) ha g1)
    (eq_trans (step a j ha hj g2) (step j i hj hi g3))).
Qed.

Lemma add_delta r b i j :
  mismatch (Tagged r b i) (Tagged r b j)=
    Digit (notB (sameBool (b i) (b j)))+mismatch (Plain r i) (Plain r j).
Proof. apply word_step. Qed.

Lemma tied x y p q (h:Digit (notB (sameBool x y))=1)
    (g:Digit (notB (sameBool p q))=1) : sameBool p x=sameBool q y.
Proof. destruct x,y,p,q;first [reflexivity|discriminate]. Qed.

Lemma uniform r h b (p:Missing r h) (s:Separated Universe (Tagged r b) 8 4) :
    MatchLamp h b.
Proof.
  apply follow;[exact (proj1 p)|].
  intros i j hi hj g. unfold StepOK,orB,sameN,three in g.
  rewrite orb_true_iff,!Nat.eqb_eq in g. destruct g as [e|e];[subst j;reflexivity|].
  assert (z:mismatch (Plain r i) (Plain r j)=3) by
    exact (eq_trans (proj2 (repaired_law r h i j p hi hj)) e).
  assert (ne:i<>j) by (intro a;subst j;rewrite first_aux in z;discriminate).
  pose proof (proj2 (proj2 s) i j (proj2 (domain i) hi) (proj2 (domain j) hj) ne) as v.
  unfold leN in v. rewrite add_delta,z in v.
  pose proof (clean_four i j ne) as k.
  apply tied.
  - unfold ShortGap,minus in e. destruct (notB (sameBool (Answer h i) (Answer h j))) eqn:ee;
      [reflexivity|change (CleanGap i j-0=3) in e;lia].
  - destruct (notB (sameBool (b i) (b j))) eqn:ee;
      [reflexivity|change (4<=0+3) in v;lia].
Qed.

Lemma two_delta x y p q (g:sameBool p x=sameBool q y) :
    sameBool p q=sameBool x y.
Proof. destruct x,y,p,q;first [reflexivity|discriminate]. Qed.

Theorem unique_bit_law : UniqueBitLaw.
Proof.
  intros r h b s p. split;[exact (uniform r h b p)|].
  intro ok. pose proof (proj2 (safety_law r h s p)) as e.
  split;[exact (proj1 e)|split].
  - intros i hi. change (S (length (Plain r i))=8).
    rewrite row_length. exact (f_equal S (proj1 s)).
  - intros i j hi hj ne.
    pose proof (eq_trans (ok i (proj1 (domain i) hi))
        (eq_sym (ok j (proj1 (domain j) hj)))) as a.
    change (4<=mismatch (Tagged r b i) (Tagged r b j)).
    rewrite add_delta,(two_delta _ _ _ _ a),<-add_delta.
    exact (proj2 (proj2 e) i j hi hj ne).
Qed.

Theorem opposites_law : OppositesLaw.
Proof.
  intros r h b i s p sep hi.
  assert (v:h<8) by exact (proj1 p).
  assert (t:i<8) by exact hi.
  assert (a:Opp i<8) by (change (7-i<8);lia).
  pose proof (uniform r h b p sep) as ok.
  pose proof (eq_trans (ok (Opp i) a) (eq_sym (ok i t))) as q.
  pose proof (opposite_law h i ltac:(change (h<16);lia) t) as y.
  unfold eqB in y |- *. rewrite y in q.
  destruct (b (Opp i)),(b i),(Answer h i);first [reflexivity|discriminate].
Qed.

Lemma profile_aux a i (va:a<16) (vi:i<8) :
    countIf Universe (fun j=>sameN (ShortGap a i j) 3)=3 /\
    countIf Universe (fun j=>sameN (CleanGap i j) 4)=6.
Proof.
  pose proof (FiveFaces.first_aux 8 (Stats a)
    (FiveFaces.first_aux 16 (fun j=>belowAll eight (Stats j)) profile_law a va) i vi) as w.
  unfold Stats,andB in w. apply andb_true_iff in w. destruct w as [t p].
  split;apply Nat.eqb_eq;assumption.
Qed.

Lemma profile_count c i a (va:a<16) (vi:i<8)
    (g:forall j,j<8 -> mismatch (c i) (c j)=ShortGap a i j) :
    Price Universe c i 3=9.
Proof.
  assert (e:Neighbors Universe c i 3=3).
  { refine (eq_trans _ (proj1 (profile_aux a i va vi))).
    unfold Neighbors,countIf. apply f_equal. apply filter_ext_in.
    intros j hj. now rewrite (g j (proj1 (domain j) hj)). }
  unfold Price. rewrite e. reflexivity.
Qed.

Theorem invoice_price_law : InvoicePriceLaw.
Proof.
  intros r h i s p hi.
  assert (t:h<8) by exact (proj1 p).
  assert (a:h<16) by lia. split.
  - exact (profile_count _ _ _ a hi (fun j hj=>proj2 (repaired_law r h i j p hi hj))).
  - assert (e:Neighbors Universe (Plain (h::r)) i 4=6).
    { refine (eq_trans _ (proj2 (profile_aux h i a hi))).
      unfold Neighbors,countIf. apply f_equal. apply filter_ext_in.
      intros j hj. pose proof (proj1 (repaired_law r h i j p hi (proj1 (domain j) hj))) as f.
      unfold eqN,push in f. now rewrite f. }
    change (timesN 4 (Neighbors Universe (Plain (h::r)) i 4)=24).
    rewrite e. reflexivity.
Qed.

Theorem seven_law : SevenLaw.
Proof.
  intros r i s hi. destruct (hole_law r s) as [h p].
  assert (a:Price Universe (Plain r) i 3=9) by exact (proj1 (invoice_price_law r h i s p hi)).
  split.
  - unfold nine. rewrite <-a.
    exact (minimum_law _ _ _ 2 _ (proj1 (safety_law _ _ s p)) (Nat.le_refl 2)
      (proj2 (domain _) hi)).
  - pose proof (proj2 (layer_size_law (Plain r i) 2)) as f.
    assert (b:length r=7) by exact (proj1 s).
    unfold eqN,width in f. rewrite row_length,b in f. exact f.
Qed.

Theorem eight_law : EightLaw.
Proof.
  intros r h i s p hi.
  assert (a:Price Universe (Plain (h::r)) i 4=24) by exact (proj2 (invoice_price_law r h i s p hi)).
  split.
  - unfold twentyFour. rewrite <-a.
    exact (minimum_law _ _ _ 3 _ (proj2 (safety_law _ _ s p))
      ltac:(change (2<=3);lia) (proj2 (domain _) hi)).
  - pose proof (proj2 (layer_size_law (Plain (h::r) i) 3)) as f.
    assert (b:length r=7) by exact (proj1 s).
    unfold eqN,width in f. rewrite row_length in f. cbn [length] in f. rewrite b in f. exact f.
Qed.

Theorem fraction_law : FractionLaw.
Proof. split;reflexivity. Qed.

Theorem late_law : LateLaw.
Proof. intros r i g f s hi a. exact (proj2 (proj2 (proj1 (seven_law r i s hi))) _ a). Qed.

Theorem all_doubles_law : AllDoublesLaw.
Proof.
  intros r h i z s p hi b. destruct (proj1 (layer_law _ _ _) b) as [len dis].
  pose proof (proj2 (safety_law r h s p)) as a.
  pose proof (proj2 (domain i) hi) as hv.
  refine (warning_law _ _ _ _ _ _ a hv (eq_trans len (proj1 (proj2 a) _ hv)) _ _);
    change (mismatch (Plain (push h r) i) z=2) in dis;
    unfold leN,ltN,two,successor,four;lia.
Qed.

Theorem example_law : ExampleLaw.
Proof. repeat split;reflexivity. Qed.

Theorem collision_law : CollisionLaw.
Proof.
  intros g f a. split.
  - apply (proj2 (layer_law _ _ _)). split;reflexivity.
  - exact (a 3 found (proj2 (domain 3) ltac:(lia)) eq_refl).
Qed.

Lemma chosen r a (k:a<length r) :
    In (label r a) r /\ forall i,atB (Plain r i) a=Answer (label r a) i.
Proof.
  revert a k. induction r as [|b r ih];intros [|a] k;cbn in k;try lia.
  - split;[left|intro i];reflexivity.
  - destruct (ih a ltac:(lia)) as [p q]. split;[right;exact p|exact q].
Qed.

Theorem every_drop_law : EveryDropLaw.
Proof.
  intros r h i a s p hi ha.
  assert (l:length (h::r)=8) by exact (f_equal S (proj1 s)).
  assert (z:a<8) by exact ha.
  destruct (chosen (h::r) a ltac:(lia)) as [y t].
  assert (v:label (h::r) a<16).
  { destruct y as [e|e].
    - assert (f:h<8) by exact (proj1 p). rewrite <-e. lia.
    - exact (proj1 (proj2 s) _ e). }
  pose proof (proj2 (safety_law r h s p)) as e.
  pose proof (puncture_law _ _ _ _ a e ha) as g.
  assert (px:Price Universe (DeleteOne (Plain (h::r)) a) i 3=9).
  { apply (profile_count _ _ _ v hi).
    intros j hj.
    assert (l1:length (Plain (h::r) i)=8) by (rewrite row_length;exact l).
    assert (l2:length (Plain (h::r) j)=8) by (rewrite row_length;exact l).
    pose proof (deletion_law _ _ a (eq_trans l1 (eq_sym l2))
      ltac:(unfold ltN,width;lia)) as eq.
    pose proof (proj1 (repaired_law r h i j p hi hj)) as f.
    unfold eqN,push in f. unfold eqN,Disagrees,addN in eq.
    rewrite t,t,f in eq. unfold DeleteOne,ShortGap,minus. lia. }
  unfold nine. rewrite <-px.
  exact (minimum_law _ _ _ 2 _ g (Nat.le_refl 2) (proj2 (domain _) hi)).
Qed.

Theorem protection_law : ProtectionLaw.
Proof.
  intros u c n p. split.
  - intros [f [ok halt]]. split;[exact (proj1 p)|split;[exact (proj1 (proj2 p))|]].
    intros i j hi hj ne.
    assert (sep:3<=mismatch (c i) (c j)) by exact (proj2 (proj2 p) i j hi hj ne).
    change (4<=mismatch (c i) (c j)).
    destruct (Nat.eq_dec (mismatch (c i) (c j)) 3) as [g|g];[|lia].
    assert (s:length (c i)=n) by exact (proj1 (proj2 p) _ hi).
    assert (t:length (c j)=n) by exact (proj1 (proj2 p) _ hj).
    pose proof (from_one _ _ (eq_trans s (eq_sym t)) 2 ltac:(lia) (or_intror sep)) as k.
    rewrite g in k.
    destruct (filter _ _) as [|w v] eqn:eq;[discriminate|].
    assert (hw:In w (filter (fun z=>sameN (mismatch (c i) z) 2) (Reach (c j)))) by
      (rewrite eq;left;reflexivity).
    apply filter_In in hw. destruct hw as [hz hh]. apply Nat.eqb_eq in hh.
    assert (p1:f w=S j) by exact (ok _ _ hj (touch _ _ hz)).
    assert (p2:f w=0) by exact (halt _ _ hi (proj2 (layer_law _ _ _)
      (conj (eq_trans (proj1 (inside _ _ hz)) (eq_trans t (eq_sym s))) hh))).
    lia.
  - intro s. exists (Nearest u c). split.
    + exact (recovery_law _ _ _ _ s ltac:(change (3<=4);lia)).
    + intros i z hi l. destruct (proj1 (layer_law _ _ _) l) as [len dis].
      refine (warning_law _ _ _ _ _ _ s hi (eq_trans len (proj1 (proj2 s) _ hi)) _ _);
        change (mismatch (c i) z=2) in dis;unfold leN,ltN,two,successor,four;lia.
Qed.

Theorem signal_law : SignalLaw.
Proof.
  intros r h b s p. pose proof (proj1 (safety_law r h s p)) as e.
  assert (t:Separated Universe (Tagged r b) 8 3).
  { split;[exact (proj1 e)|split].
    - intros i hi. exact (f_equal S (proj1 (proj2 e) _ hi)).
    - intros i j hi hj ne.
      pose proof (proj2 (proj2 e) i j hi hj ne) as a.
      change (3<=mismatch (Tagged r b i) (Tagged r b j)).
      change (3<=mismatch (Plain r i) (Plain r j)) in a. rewrite add_delta. lia. }
  exact (iff_trans (protection_law _ _ _ t) (unique_bit_law r h b s p)).
Qed.

Theorem refusal_law : RefusalLaw.
Proof.
  intros r g f s k halt.
  assert (p:9<=length (WrongSet (Plain r) 0 2 (Late g f))) by
    exact (late_law r 0 g f s ltac:(change (0<8);lia) k).
  destruct (WrongSet (Plain r) 0 2 (Late g f)) as [|z t] eqn:e;[cbn in p;lia|].
  assert (w:In z (WrongSet (Plain r) 0 2 (Late g f))) by (rewrite e;left;reflexivity).
  unfold WrongSet,presentB in w. apply filter_In in w. destruct w as [a b].
  apply bad_iff in b. exact (proj1 b (halt 0 z (proj2 (domain 0) ltac:(lia)) a)).
Qed.
