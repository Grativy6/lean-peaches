From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak OneMoreBit.

Definition Entry := (nat * nat)%type.
Definition Ledger := list Entry.
Definition make (x y:nat) : Entry := (x,y).
Definition left (e:Entry) := fst e.
Definition right (e:Entry) := snd e.
Definition entryEq (x y:Entry) := x=y.
Definition bothEntries (p:Entry -> Prop) := forall e, p e.
Fixpoint walk (start:Entry) (advance:Entry -> Entry) (n:nat) : Entry :=
  match n with 0=>start | S k=>advance (walk start advance k) end.
Fixpoint ramp (f:nat->Entry) (n:nat) : Ledger :=
  match n with 0=>[] | S k=>f (S k)::ramp f k end.
Fixpoint groups (f:nat->Ledger) (n:nat) : Ledger :=
  match n with 0=>[] | S k=>f k++groups f k end.
Fixpoint adding (f:nat->nat) (n:nat) : nat :=
  match n with 0=>0 | S k=>f k+adding f k end.
Fixpoint triangle (n:nat) : nat :=
  match n with 0=>0 | S k=>S k+triangle k end.
Definition seat (e:Entry) (r:Ledger) := In e r.
Definition different (r:Ledger) := NoDup r.
Definition cards (r:Ledger) := length r.
Definition selectFees (f:Entry -> nat) (s:Ledger) := map f s.
Fixpoint sumPossible (p:Entry->nat->Prop) (r:Ledger) (x:nat) : Prop :=
  match r with []=>x=0 | e::s=> exists m y, p e m /\ sumPossible p s y /\ x=m+y end.
Fixpoint dense (r:Row) : Prop :=
  match r with []=> True | x::t=> x<=mass t+1 /\ dense t end.
Fixpoint chooseFee (r:Row) (x:nat) : Prop :=
  match r with []=> x=0 | w::t=> exists y, chooseFee t y /\ (x=w+y \/ x=2*w+y) end.
Definition fitsIn (p:nat->Prop) (count:nat) : Prop :=
  exists code read:nat->nat, forall x, p x -> code x<count /\ read (code x)=x.
Definition History := list Row.
Fixpoint history (k:nat) : History :=
  match k with 0=>[[]] | S n=>map (cons 0) (history n)++map (cons 1) (history n) end.
Definition inRoll (r:Row) (s:History) := In r s.
Definition noRepeat (s:History) := NoDup s.
Definition number (s:History) := length s.
Fixpoint assess (v r:Row) : nat :=
  match v,r with w::t,b::s => (if b=?0 then w else 2*w)+assess t s | _,_=>0 end.
Definition whereTrue (s:History) (p:Row -> bool) := filter p s.
Definition binary (s:Row) := forall a,In a s -> a<=1.
Definition capExample := 512.
Definition midBill := 42.

Definition BackC : nat -> nat -> nat :=
fun c d => minus (times three c) (successor (times two d))
.

Definition BackD : nat -> nat -> nat :=
fun c d => minus (successor (times three d)) (times four c)
.

Definition NextRoot : Entry -> Entry :=
fun e => make (FirstNext (left e) (right e)) (OtherNext (left e) (right e))
.

Definition AtRoot : nat -> Entry :=
walk (make six eight) NextRoot
.

Definition RootC : nat -> nat :=
fun i => left (AtRoot i)
.

Definition RootD : nat -> nat :=
fun i => right (AtRoot i)
.

Definition Period : nat -> nat :=
fun i => times two (times (RootC i) (RootC i))
.

Definition Peak : nat -> nat -> nat :=
fun i n => times n (Period i)
.

Definition NextHigh : nat -> nat -> nat :=
fun i n => minus (Peak i n) (times n two)
.

Definition Report : nat -> nat -> Entry :=
fun i n => make (Peak i n) (NextHigh i n)
.

Definition Length : nat -> nat -> nat :=
fun b i => ratio b (Period i)
.

Definition Closed : nat -> nat -> Prop :=
fun b k => ltN b (Period k)
.

Definition Legal : nat -> nat -> nat -> Prop :=
fun b i n => both (ltN zero n) (leN n (Length b i))
.

Definition FlatList : nat -> nat -> Ledger :=
fun b i => ramp (Report i) (Length b i)
.

Definition Book : nat -> nat -> Ledger :=
fun b => groups (FlatList b)
.

Definition Callback : nat -> nat -> nat -> Prop :=
fun b h j => both (leN h b) (Tie h j)
.

Definition Count : nat -> nat -> nat :=
fun b => adding (Length b)
.

Definition Lower : Entry -> nat :=
fun e => ratio (Delta (left e) (right e)) two
.

Definition Baseline : nat -> nat -> nat :=
fun b => adding (fun i => triangle (Length b i))
.

Definition Given : nat -> nat -> Row :=
fun b k => selectFees Lower (Book b k)
.

Definition Charged : Entry -> nat -> Prop :=
fun e => Feasible (left e) (right e)
.

Definition Invoice : nat -> nat -> nat -> Prop :=
fun b k => sumPossible Charged (Book b k)
.

Definition Interval : nat -> nat -> Prop :=
fun w t => both (leN w t) (leN t (times two w))
.

Definition Width : nat -> nat -> nat -> Prop :=
fun b k l => fitsIn (Invoice b k) (power l)
.

Definition Replies : nat -> nat -> History :=
fun b k => history (Count b k)
.

Definition Bill : nat -> nat -> Row -> nat :=
fun b k s => assess (Given b k) s
.

Definition Ways : nat -> nat -> nat -> History :=
fun b k x => whereTrue (Replies b k) (fun r => sameN (Bill b k r) x)
.

Definition Multiplicity : nat -> nat -> nat -> nat :=
fun b k x => number (Ways b k x)
.

Definition LineUp : Row -> nat -> Row -> Row :=
fun a d z => unite a (push d z)
.

Definition WholeFile : nat -> nat -> nat -> Prop :=
fun b k l => CanLabel (number (Replies b k)) (power l)
.

Definition DownLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (both (ltN (BackC c d) c)
  (both (eqN c (FirstNext (BackC c d) (BackD c d)))
   (both (eqN d (OtherNext (BackC c d) (BackD c d)))
     (either (both (eqN (BackC c d) one) (eqN (BackD c d) one))
         (Overlap (BackC c d) (BackD c d))))))))
.

Definition SeedsLaw : Prop :=
allN (fun i =>
  Overlap (RootC i) (RootD i))
.

Definition AllSeedsLaw : Prop :=
allN (fun c => allN (fun d =>
  iffP (Overlap c d) (someN (fun i => entryEq (AtRoot i) (make c d)))))
.

Definition RiseLaw : Prop :=
allN (fun i => allN (fun j =>
  implies (ltN i j) (ltN (Period i) (Period j))))
.

Definition StartLaw : Prop :=
allN (fun i =>
  ltN i (Period i))
.

Definition StopLaw : Prop :=
allN (fun b =>
  someN (fun k => Closed b k))
.

Definition EntryLaw : Prop :=
allN (fun i => allN (fun n =>
  implies (ltN zero n) (both (Tie (Peak i n) (NextHigh i n)) (eqN (Lower (Report i n)) n))))
.

Definition AllSlotsLaw : Prop :=
allN (fun h => allN (fun j =>
  iffP (Tie h j) (someN (fun i => someN (fun n => both (ltN zero n) (entryEq (Report i n) (make h j)))))))
.

Definition IndexLaw : Prop :=
allN (fun i => allN (fun j => allN (fun n => allN (fun m =>
  implies (ltN zero n) (implies (ltN zero m) (implies (entryEq (Report i n) (Report j m)) (both (eqN i j) (eqN n m))))))))
.

Definition PositionLaw : Prop :=
allN (fun b => allN (fun i => allN (fun n =>
  iffP (Legal b i n) (both (ltN zero n) (leN (Peak i n) b)))))
.

Definition BracketLaw : Prop :=
allN (fun b => allN (fun i => allN (fun k =>
  iffP (eqN (Length b i) k)
   (both (leN (Peak i k) b) (ltN b (Peak i (successor k)))))))
.

Definition EnumerateLaw : Prop :=
allN (fun b => allN (fun k => bothEntries (fun e =>
  iffP (seat e (Book b k))
 (someN (fun i => someN (fun n => both (ltN i k)
    (both (Legal b i n) (entryEq e (Report i n)))))))))
.

Definition OnceLaw : Prop :=
allN (fun b => allN (fun k =>
  different (Book b k)))
.

Definition EverythingLaw : Prop :=
allN (fun b => allN (fun k => allN (fun h => allN (fun j =>
  implies (Closed b k) (iffP (seat (make h j) (Book b k)) (Callback b h j))))))
.

Definition RosterLaw : Prop :=
allN (fun b => allN (fun k =>
  eqN (cards (Book b k)) (Count b k)))
.

Definition CutLaw : Prop :=
allN (fun b => allN (fun k =>
  iffP (Closed b k) (allN (fun h => allN (fun j => implies (Callback b h j) (seat (make h j) (Book b k)))))))
.

Definition ChargeLaw : Prop :=
allN (fun b => allN (fun k => bothEntries (fun e => allN (fun x =>
  implies (seat e (Book b k)) (iffP (Charged e x) (either (eqN x (Lower e)) (eqN x (times two (Lower e)))))))))
.

Definition ReduceLaw : Prop :=
allN (fun b => allN (fun k => allN (fun x =>
  iffP (Invoice b k x) (chooseFee (Given b k) x))))
.

Definition TriangleLaw : Prop :=
allN (fun n =>
  eqN (times two (triangle n)) (times n (successor n)))
.

Definition SumLaw : Prop :=
allN (fun b => allN (fun k =>
  eqN (mass (Given b k)) (Baseline b k)))
.

Definition DenseLaw : Prop :=
allN (fun b => allN (fun k =>
  dense (Given b k)))
.

Definition DenseRangeLaw : Prop :=
allRows (fun r => allN (fun t =>
  implies (dense r) (iffP (chooseFee r t) (Interval (mass r) t))))
.

Definition JointLaw : Prop :=
allN (fun b => allN (fun k => allN (fun x =>
  iffP (Invoice b k x) (Interval (Baseline b k) x))))
.

Definition JointBitsLaw : Prop :=
allN (fun b => allN (fun k => allN (fun l =>
  iffP (Width b k l) (leN (successor (Baseline b k)) (power l)))))
.

Definition ShapesLaw : Prop :=
allN (fun n => allRows (fun r =>
  iffP (inRoll r (history n)) (both (eqN (total r) n) (binary r))))
.

Definition ListLaw : Prop :=
allN (fun n =>
  both (noRepeat (history n)) (eqN (number (history n)) (power n)))
.

Definition HistoryLaw : Prop :=
allN (fun b => allN (fun k =>
  both (noRepeat (Replies b k)) (eqN (number (Replies b k)) (power (Count b k)))))
.

Definition IndividualBitsLaw : Prop :=
allN (fun b => allN (fun k => allN (fun l =>
  iffP (WholeFile b k l) (leN (Count b k) l))))
.

Definition StatementsLaw : Prop :=
allN (fun b => allN (fun k => allRows (fun r => allN (fun x =>
  iffP (inRoll r (Ways b k x))
    (both (inRoll r (Replies b k)) (eqN (Bill b k r) x))))))
.

Definition CoverageLaw : Prop :=
allN (fun b => allN (fun k => allN (fun x =>
  iffP (Invoice b k x) (someRow (fun r => inRoll r (Ways b k x))))))
.

Definition DifferenceLaw : Prop :=
allN (fun b => allN (fun k => allRows (fun a => allN (fun w => allRows (fun z => allRows (fun s => allRows (fun u =>
  implies (eqR (Given b k) (LineUp a w z))
    (implies (inRoll s (history (total a))) (implies (inRoll u (history (total z)))
       (both (inRoll (LineUp s zero u) (Replies b k))
         (both (inRoll (LineUp s one u) (Replies b k))
           (both (ltN zero w)
             (eqN (Bill b k (LineUp s one u)) (addN w (Bill b k (LineUp s zero u))))))))))))))))
.

Definition FortyTwoLaw : Prop :=
both (Closed capExample one) (both (eqN (Count capExample one) (addN six one))
   (eqN (Multiplicity capExample one midBill) eight))
.



Lemma first_aux u v :
    2*(FirstNext u v * FirstNext u v) + v*(v+1) =
    OtherNext u v * (OtherNext u v+1) + 2*(u*u).
Proof.
  unfold FirstNext,OtherNext,successor,addN,times,two,three,four.
  nia.
Qed.

Lemma smaller c d (w:Overlap c d) :
    c<=d /\ 2*d+1<3*c /\ 4*c<=3*d+1.
Proof.
  assert (b:6<=c) by exact (proj1 (fundamental_law _ _ w)).
  assert (t:2*(c*c)=d*(d+1)).
  { rewrite Nat.add_1_r. exact (proj2 (proj2 w)). }
  split;[nia|]. split.
  - destruct (Nat.le_gt_cases (3*c) (2*d+1));[|lia].
    assert (3*c*(3*c)<=(2*d+1)*(2*d+1)) by (apply Nat.mul_le_mono;lia). nia.
  - destruct (Nat.le_gt_cases (4*c) (3*d+1));[lia|].
    assert ((3*d+2)*(3*d+2)<=4*c*(4*c)) by (apply Nat.mul_le_mono;lia). nia.
Qed.

Theorem down_law : DownLaw.
Proof.
  intros c d w. destruct (smaller _ _ w) as [l [e q]].
  assert (a:0<BackC c d /\ BackC c d<c)
    by (unfold BackC,minus,times,successor,two,three;lia).
  assert (ec:c=FirstNext (BackC c d) (BackD c d))
    by (unfold FirstNext,BackC,BackD,minus,three,two,four,times,addN,successor;lia).
  assert (ed:d=OtherNext (BackC c d) (BackD c d))
    by (unfold OtherNext,BackC,BackD,minus,three,two,four,times,addN,successor;lia).
  pose proof (first_aux (BackC c d) (BackD c d)) as p.
  rewrite <-ec,<-ed in p.
  assert (t:2*(c*c)=d*(d+1)) by (rewrite Nat.add_1_r;exact (proj2 (proj2 w))).
  assert (idn:2*(BackC c d*BackC c d)=BackD c d*(BackD c d+1)) by lia.
  split;[exact (proj2 a)|]. split;[exact ec|]. split;[exact ed|].
  unfold either,both,Overlap,eqN,leN,one,two,times,successor.
  destruct (Nat.eq_dec (BackC c d) 1) as [z|z].
  - left. split;[exact z|]. nia.
  - right. split;[lia|]. split;[nia|rewrite <- (Nat.add_1_r (BackD c d));exact idn].
Qed.

Lemma root_step i : AtRoot (S i)=NextRoot (AtRoot i).
Proof. reflexivity. Qed.

Theorem seeds_law : SeedsLaw.
Proof.
  intro i. induction i as [|i ih];[exact seed|exact (proj1 (renew_law _ _ ih))].
Qed.

Theorem all_seeds_law : AllSeedsLaw.
Proof.
  intros c d. split.
  - revert d. induction c using (well_founded_induction lt_wf).
    intros d w. destruct (down_law _ _ w) as [z [f [g t]]].
    unfold eqN in f,g. destruct t as [[x y]|p].
    + unfold eqN,one in x,y. rewrite x,y in f,g. exists 0.
      change ((FirstNext 1 1,OtherNext 1 1)=(c,d)). rewrite <-f,<-g. reflexivity.
    + destruct (H _ z _ p) as [i r]. unfold entryEq in r.
      exists (S i). unfold entryEq. rewrite root_step,r.
      change ((FirstNext (BackC c d) (BackD c d),OtherNext (BackC c d) (BackD c d))=(c,d)).
      rewrite <-f,<-g. reflexivity.
  - intros [i r]. pose proof (seeds_law i) as h. unfold RootC,RootD in h. unfold entryEq in r.
    rewrite r in h. exact h.
Qed.

Lemma root_rise i : RootC i<RootC (S i).
Proof. exact (proj1 (proj2 (renew_law _ _ (seeds_law i)))). Qed.

Lemma root_order i j (e:i<j) : RootC i<RootC j.
Proof.
  induction j as [|j ih];[lia|]. destruct (Nat.eq_dec i j) as [x|x].
  - subst i. apply root_rise.
  - specialize (ih ltac:(lia)). pose proof (root_rise j). lia.
Qed.

Lemma positive i : 0<RootC i.
Proof.
  assert (2<=RootC i) by exact (proj1 (seeds_law i)). lia.
Qed.

Theorem rise_law : RiseLaw.
Proof.
  intros i j e. pose proof (root_order _ _ e) as p.
  unfold Period,ltN,times,two. nia.
Qed.

Theorem start_law : StartLaw.
Proof.
  intro i. change (i<Period i).
  induction i as [|i ih].
  - change (0<72). lia.
  - assert (Period i<Period (S i)) by exact (rise_law i _ (Nat.lt_succ_diag_r _)). lia.
Qed.

Theorem stop_law : StopLaw.
Proof. intro b. exists b. exact (start_law b). Qed.

Lemma atleast i : 2<=Period i.
Proof. pose proof (positive i). unfold Period,times,two. nia. Qed.

Lemma paid i n : Peak i n=NextHigh i n+n*2.
Proof.
  pose proof (atleast i). unfold NextHigh,minus,Peak,times,two.
  assert (n*2<=n*Period i) by (apply Nat.mul_le_mono_l;lia). lia.
Qed.

Lemma per i n : Peak i n=n*2*(RootC i*RootC i).
Proof. unfold Peak,Period,times,two. rewrite Nat.mul_assoc. reflexivity. Qed.

Theorem entry_law : EntryLaw.
Proof.
  intros i n p. split.
  - apply (proj2 (tie_law _ _)). exists (RootC i),(RootD i),n.
    exact (conj (seeds_law i) (conj p (conj (per i n) (paid i n)))).
  - change ((Peak i n-NextHigh i n)/2=n).
    pose proof (paid i n). replace (Peak i n-NextHigh i n) with (n*2) by lia.
    apply Nat.div_mul. lia.
Qed.

Theorem all_slots_law : AllSlotsLaw.
Proof.
  intros h j. split.
  - intro e. destruct (proj1 (tie_law h j) e) as [c [d [n [t [hp [x y]]]]]].
    destruct (proj1 (all_seeds_law c d) t) as [i w].
    assert (c1:RootC i=c) by exact (f_equal left w).
    assert (a:Peak i n=h) by (rewrite per,c1;symmetry;exact x).
    pose proof (paid i n) as b. change (h=j+n*2) in y.
    exists i,n. split;[exact hp|].
    change ((Peak i n,NextHigh i n)=(h,j)). f_equal;lia.
  - intros [i [n [p q]]].
    assert (a:Peak i n=h) by exact (f_equal left q).
    assert (b:NextHigh i n=j) by exact (f_equal right q).
    rewrite <-a,<-b. exact (proj1 (entry_law _ _ p)).
Qed.

Theorem index_law : IndexLaw.
Proof.
  intros i j n m pn pm q.
  assert (a:Peak i n=Peak j m) by exact (f_equal left q).
  assert (b:NextHigh i n=NextHigh j m) by exact (f_equal right q).
  pose proof (paid i n). pose proof (paid j m).
  assert (n=m) by lia. subst m.
  change (n*Period i=n*Period j) in a. apply Nat.mul_cancel_l in a;[|unfold ltN,zero in pn;lia].
  split;[|reflexivity]. unfold eqN. destruct (Nat.lt_trichotomy i j) as [u|[u|u]];[|assumption|].
  - assert (Period i<Period j) by exact (rise_law _ _ u). lia.
  - assert (Period j<Period i) by exact (rise_law _ _ u). lia.
Qed.

Lemma p_pos i : 0<Period i.
Proof. pose proof (atleast i). lia. Qed.

Lemma division b i :
   b / Period i * Period i<=b /\ b<(b / Period i+1)*Period i.
Proof.
  pose proof (p_pos i). pose proof (Nat.div_mod b (Period i) ltac:(lia)).
  pose proof (Nat.mod_upper_bound b (Period i) ltac:(lia)). nia.
Qed.

Theorem position_law : PositionLaw.
Proof.
  intros b i n. change ((0<n /\ n<=b/Period i) <-> 0<n /\ n*Period i<=b).
  pose proof (division b i). pose proof (p_pos i). split;intros [l r];split;try lia.
  - nia.
  - destruct (Nat.le_gt_cases n (b/Period i));[lia|]. nia.
Qed.

Theorem bracket_law : BracketLaw.
Proof.
  intros b i k. change (b/Period i=k <-> k*Period i<=b /\ b<(S k)*Period i).
  pose proof (division b i). pose proof (p_pos i). split.
  - intros <-. nia.
  - intros [u v]. destruct (Nat.lt_trichotomy k (b/Period i)) as [a|[a|a]];nia.
Qed.

Lemma one_group i n e : In e (ramp (Report i) n) <->
    exists z, 0<z /\ z<=n /\ e=Report i z.
Proof.
  induction n as [|n ih].
  - split;[contradiction|intros [z [a [b _]]];lia].
  - cbn [ramp In]. rewrite ih. split.
    + intros [x|[z [g [q u]]]].
      * exists (S n). repeat split;[lia|lia|symmetry;assumption].
      * exists z. split;[exact g|split;[lia|exact u]].
    + intros [z [g [q u]]]. destruct (Nat.eq_dec z (S n)) as [p|p].
      * subst z. left. symmetry;exact u.
      * right. exists z. split;[exact g|split;[lia|exact u]].
Qed.

Lemma step_book b k : Book b (S k)=FlatList b k++Book b k.
Proof. reflexivity. Qed.

Theorem enumerate_law : EnumerateLaw.
Proof.
  intros b k e. change (In e (Book b k) <-> exists i n,i<k /\ Legal b i n /\ e=Report i n).
  induction k as [|k ih].
  - split;[contradiction|intros [i [n [h _]]];lia].
  - rewrite step_book,in_app_iff,ih. unfold FlatList. rewrite one_group.
    split.
    + intros [[z [t [l s]]]|[i [n [g [f q]]]]].
      * exists k,z. split;[lia|]. exact (conj (conj t l) s).
      * exists i,n. split;[lia|exact (conj f q)].
    + intros [i [n [g [f q]]]]. destruct (Nat.eq_dec i k) as [u|u].
      * subst i. left. exists n. exact (conj (proj1 f) (conj (proj2 f) q)).
      * right. exists i,n. split;[lia|exact (conj f q)].
Qed.

Lemma one_unique i n : NoDup (ramp (Report i) n).
Proof.
  induction n as [|n ih];[constructor|]. cbn [ramp]. constructor;[|exact ih].
  intro h. destruct (proj1 (one_group _ _ _) h) as [z [p [k t]]].
  assert (q:S n=z) by exact (proj2 (index_law i i _ _ (Nat.lt_0_succ n) p t)).
  lia.
Qed.

Theorem once_law : OnceLaw.
Proof.
  intros b k. change (NoDup (Book b k)). induction k as [|k ih];[constructor|].
  rewrite step_book. apply NoDup_app;[apply one_unique|exact ih|]. intros x hx hy.
  destruct (proj1 (one_group k (Length b k) x) hx) as [n [p [_ l]]].
  destruct (proj1 (enumerate_law b k x) hy) as [i [m [f [z r]]]].
  assert (h:k=i) by exact (proj1 (index_law k i n m p (proj1 z) (eq_trans (eq_sym l) r))).
  unfold ltN in f. lia.
Qed.

Lemma close_upper b k i n (w:Closed b k) (p:Legal b i n) : i<k.
Proof.
  change (b<Period k) in w. assert (pn:0<n) by exact (proj1 p).
  assert (h:Peak i n<=b) by exact (proj2 (proj1 (position_law _ _ _) p)).
  assert (m:Period i<=Peak i n) by (unfold Peak,times;nia).
  destruct (Nat.lt_trichotomy k i) as [u|[u|u]].
  - assert (t:Period k<Period i) by exact (rise_law _ _ u). lia.
  - subst i. lia.
  - exact u.
Qed.

Theorem everything_law : EverythingLaw.
Proof.
  intros b k h j w. split.
  - intro he. destruct (proj1 (enumerate_law _ _ _) he) as [i [n [_ [p e]]]].
    assert (a:h=Peak i n) by exact (f_equal left e).
    assert (z:j=NextHigh i n) by exact (f_equal right e).
    rewrite a,z. split;[exact (proj2 (proj1 (position_law _ _ _) p))|
                       exact (proj1 (entry_law _ _ (proj1 p)))].
  - intros [u t]. destruct (proj1 (all_slots_law _ _) t) as [i [n [g e]]].
    assert (a:Peak i n=h) by exact (f_equal left e).
    assert (legal:Legal b i n).
    { apply (proj2 (position_law _ _ _)). split;[exact g|rewrite a;exact u]. }
    apply (proj2 (enumerate_law _ _ _)). exists i,n.
    exact (conj (close_upper _ _ _ _ w legal) (conj legal (eq_sym e))).
Qed.

Lemma ramp_length (f:nat->Entry) k : length (ramp f k)=k.
Proof. induction k;[reflexivity|cbn [ramp length];congruence]. Qed.

Theorem roster_law : RosterLaw.
Proof.
  intros b k. change (length (Book b k)=adding (Length b) k).
  induction k as [|k ih];[reflexivity|].
  rewrite step_book,length_app,ih. unfold FlatList. rewrite ramp_length. reflexivity.
Qed.

Theorem cut_law : CutLaw.
Proof.
  intros b k. split.
  - intros h i j e. exact (proj2 (everything_law _ _ _ _ h) e).
  - intro all. change (b<Period k). destruct (Nat.le_gt_cases (Period k) b) as [l|l];[|exact l].
    assert (x:Peak k 1<=b) by (change (1*Period k<=b);lia).
    pose proof (all (Peak k 1) (NextHigh k 1) (conj x (proj1 (entry_law k 1 (Nat.lt_0_succ _))))) as h.
    destruct (proj1 (enumerate_law b k (Report k 1)) h) as [i [n [g [t u]]]].
    assert (a:k=i) by exact (proj1 (index_law k i 1 n (Nat.lt_0_succ _) (proj1 t) u)).
    unfold ltN in g. lia.
Qed.

Lemma two_prices h j (w:Tie h j) :
    forall x, Feasible h j x <-> x=(h-j)/2 \/ x=2*((h-j)/2).
Proof.
  destruct (proj1 (tie_law h j) w) as [c [d [n [_ [pn [_ e]]]]]].
  change (h=j+n*2) in e.
  assert (ed:(h-j)/2=n) by (replace (h-j) with (n*2) by lia;apply Nat.div_mul;lia).
  assert (only:forall x,Feasible h j x -> x=(h-j)/2 \/ x=2*((h-j)/2)).
  { intros x [r [s [v [f z]]]].
    destruct (direction_law h j r s v w f) as [a b]. unfold eqN in z.
    destruct (Twin v) eqn:u.
    - assert (timesAll r=(h-j)/2) by (apply (proj1 b);reflexivity). lia.
    - assert (timesAll r=h-j) by (apply (proj1 a);reflexivity). lia. }
  intro x. split;[apply only|].
  intro p. destruct w as [a [b [l [fa fb]]]].
  pose proof (only a fa). pose proof (only b fb). unfold ltN in l.
  assert (g:x=a \/ x=b) by lia. destruct g;subst;assumption.
Qed.

Theorem charge_law : ChargeLaw.
Proof.
  intros b k e x p. destruct (proj1 (enumerate_law b k e) p) as [i [n [_ [g r]]]].
  unfold entryEq in r. subst e. exact (two_prices _ _ (proj1 (entry_law i n (proj1 g))) x).
Qed.

Lemma reduce_book (s:Ledger)
    (p:forall e,In e s -> forall x, Charged e x <-> x=Lower e \/ x=2*Lower e) (x:nat) :
    sumPossible Charged s x <-> chooseFee (map Lower s) x.
Proof.
  revert x. induction s as [|e t ih];intro x;[reflexivity|].
  pose proof (p e (or_introl eq_refl)) as h.
  specialize (ih (fun z f=>p z (or_intror f))).
  cbn [sumPossible map chooseFee]. split.
  - intros [m [y [a [u z]]]]. exists y. split;[apply ih,u|].
    apply h in a. destruct a;subst;auto.
  - intros [y [g [u|u]]].
    + exists (Lower e),y. split;[apply h;left;reflexivity|split;[apply ih,g|exact u]].
    + exists (2*Lower e),y. split;[apply h;right;reflexivity|split;[apply ih,g|exact u]].
Qed.

Theorem reduce_law : ReduceLaw.
Proof.
  intros b k x. exact (reduce_book (Book b k) (fun e he t=>charge_law b k e t he) x).
Qed.

Theorem triangle_law : TriangleLaw.
Proof.
  intro n. change (2*triangle n=n*S n).
  induction n as [|n ih];[reflexivity|cbn [triangle];nia].
Qed.

Lemma mass_join (a b:Row) : mass (a++b)=mass a+mass b.
Proof. induction a;cbn [mass app];lia. Qed.

Lemma ramp_fees i n :
    mass (map Lower (ramp (Report i) n))=triangle n.
Proof.
  induction n as [|n ih];[reflexivity|].
  assert (a:Lower (Report i (S n))=S n) by exact (proj2 (entry_law i _ (Nat.lt_0_succ n))).
  cbn [ramp map mass triangle]. rewrite ih,a. reflexivity.
Qed.

Theorem sum_law : SumLaw.
Proof.
  intros b k. change (mass (map Lower (Book b k))=adding (fun i=>triangle (Length b i)) k).
  induction k as [|k ih];[reflexivity|].
  rewrite step_book,map_app,mass_join,ih. unfold FlatList. rewrite ramp_fees. reflexivity.
Qed.

Lemma large_triangle n : n<=triangle n.
Proof. destruct n;cbn [triangle];lia. Qed.

Lemma ramp_dense i n r (p:dense r) :
    dense (map Lower (ramp (Report i) n) ++ r).
Proof.
  induction n as [|n ih];[exact p|].
  assert (a:Lower (Report i (S n))=S n) by exact (proj2 (entry_law i _ (Nat.lt_0_succ n))).
  cbn [ramp map app dense]. split;[rewrite a,mass_join,ramp_fees;pose proof (large_triangle n);lia|exact ih].
Qed.

Theorem dense_law : DenseLaw.
Proof.
  intros b k. change (dense (map Lower (Book b k))).
  induction k as [|k ih];[exact I|].
  rewrite step_book,map_app. unfold FlatList. apply ramp_dense,ih.
Qed.

Theorem dense_range_law : DenseRangeLaw.
Proof.
  intros r t ok. unfold iffP,Interval,both,leN,times,two.
  revert t. induction r as [|w r ih];intro t;[cbn;lia|].
  cbn [dense] in ok. destruct ok as [p f]. specialize (ih f). cbn [chooseFee mass].
  split.
  - intros [y [h e]]. apply ih in h. lia.
  - intro h. destruct (Nat.le_gt_cases t (w+2*mass r)) as [z|z].
    + exists (t-w). split;[apply ih|left];lia.
    + exists (t-2*w). split;[apply ih|right];lia.
Qed.

Theorem joint_law : JointLaw.
Proof.
  intros b k x. unfold iffP.
  pose proof (sum_law b k) as e. unfold eqN in e. rewrite <-e.
  exact (iff_trans (reduce_law _ _ _) (dense_range_law _ _ (dense_law _ _))).
Qed.

Theorem joint_bits_law : JointBitsLaw.
Proof.
  intros b k l. split.
  - intros [code [read f]].
    assert (prices:forall x, x<S (Baseline b k) -> Invoice b k (Baseline b k+x)).
    { intros x d. apply (proj2 (joint_law _ _ _)). unfold Interval,both,leN,times,two. lia. }
    apply (proj1 (capacity_law _ _)).
    exists (fun x=>code (Baseline b k+x)). split.
    + intros x e. apply (proj1 (f _ (prices x e))).
    + apply (proj2 (label_law _ _)). intros i j hi hj same.
      pose proof (proj2 (f _ (prices i hi))) as p.
      pose proof (proj2 (f _ (prices j hj))) as q.
      change (code (Baseline b k+i)=code (Baseline b k+j)) in same.
      rewrite same,q in p. unfold eqN. lia.
  - intro h. change (S (Baseline b k)<=power l) in h.
    exists (fun x=>x-Baseline b k),(fun i=>Baseline b k+i).
    intros x hx. apply (proj1 (joint_law _ _ _)) in hx.
    unfold Interval,both,leN,times,two in hx. lia.
Qed.

Lemma bit_split x t : binary (x::t) <-> x<=1 /\ binary t.
Proof.
  unfold binary. split.
  - intro h. split;[apply h;left;reflexivity|intros a p;apply h;right;exact p].
  - intros [e h] a [<-|p];[exact e|apply h,p].
Qed.

Lemma head_bit n x r : In (x::r) (history (S n)) <-> x<=1 /\ In r (history n).
Proof.
  cbn [history]. rewrite in_app_iff,!in_map_iff.
  split.
  - intros [[a [e h]]|[a [e h]]];injection e;intros;subst;split;auto;lia.
  - intros [p h]. assert (e:x=0 \/ x=1) by lia.
    destruct e as [e|e];subst x;[left|right];exists r;split;[reflexivity|exact h|reflexivity|exact h].
Qed.

Theorem shapes_law : ShapesLaw.
Proof.
  intros n r. change (In r (history n) <-> length r=n /\ binary r).
  revert r. induction n as [|n ih];intros [|x t].
  - cbn. unfold binary. cbn. tauto.
  - split;[intros [e|[]];discriminate|intros [e _];discriminate].
  - cbn [history]. rewrite in_app_iff,!in_map_iff.
    split;[intros [[a [e _]]|[a [e _]]];discriminate|intros [e _];discriminate].
  - rewrite head_bit,ih,bit_split. cbn [length]. intuition lia.
Qed.

Lemma prefixed s x (p:NoDup (A:=Row) s) : NoDup (map (cons x) s).
Proof.
  induction p as [|a s np p ih];[constructor|]. cbn [map]. constructor;[|exact ih].
  intro h. apply in_map_iff in h. destruct h as [b [e u]]. injection e. intros. subst. contradiction.
Qed.

Theorem list_law : ListLaw.
Proof.
  intro n. change (NoDup (history n) /\ length (history n)=2^n).
  induction n as [|n [p q]].
  - split;[constructor;[intro h;contradiction|constructor]|reflexivity].
  - cbn [history]. split.
    + apply NoDup_app;[apply prefixed,p|apply prefixed,p|].
      intros a x y. apply in_map_iff in x,y. destruct x as [u [eq _]],y as [v [ep _]].
      subst a. discriminate.
    + rewrite length_app,!length_map.
      change (@length Row (history n)+ @length Row (history n)=2^S n).
      change (@length Row (history n)=2^n) in q. rewrite q. cbn [Nat.pow]. lia.
Qed.

Theorem history_law : HistoryLaw.
Proof. intros b k. exact (list_law (Count b k)). Qed.

Theorem individual_bits_law : IndividualBitsLaw.
Proof.
  intros b k l. pose proof (proj2 (history_law b k)) as e.
  unfold eqN in e. unfold WholeFile,iffP. rewrite e.
  apply iff_trans with (B:=leN (power (Count b k)) (power l));[exact (capacity_law _ _)|].
  symmetry. apply Nat.pow_le_mono_r_iff. lia.
Qed.

Theorem statements_law : StatementsLaw.
Proof.
  intros b k r x. unfold Ways,inRoll,whereTrue,both,iffP,sameN,eqN.
  rewrite filter_In,Nat.eqb_eq. reflexivity.
Qed.

Lemma possible_hist (r:Row) x : chooseFee r x <->
    exists s, In s (history (length r)) /\ assess r s=x.
Proof.
  revert x. induction r as [|w t ih];intro x.
  - cbn. split;[intro e;exists [];auto|intros [s [[p|[]] g]];subst;reflexivity].
  - cbn [chooseFee length]. split.
    + intros [y [p [e|e]]];destruct (proj1 (ih _) p) as [s [g z]].
      * exists (0::s). split;[apply head_bit;split;[lia|exact g]|]. cbn [assess]. rewrite z. symmetry;assumption.
      * exists (1::s). split;[apply head_bit;split;[lia|exact g]|]. cbn [assess]. rewrite z. symmetry;assumption.
    + intros [[|a s] [q e]].
      * cbn [history] in q. rewrite in_app_iff,!in_map_iff in q.
        destruct q as [[u [z _]]|[u [z _]]];discriminate.
      * apply head_bit in q. destruct q as [p f]. exists (assess t s).
        split;[apply ih;exists s;split;[exact f|reflexivity]|].
        cbn [assess] in e. destruct (a=?0);lia.
Qed.

Lemma line_count b k : length (Given b k)=Count b k.
Proof.
  unfold Given,selectFees. rewrite length_map. exact (roster_law _ _).
Qed.

Theorem coverage_law : CoverageLaw.
Proof.
  intros b k x. change (Invoice b k x <-> exists r,inRoll r (Ways b k x)).
  pose proof (reduce_law b k x) as t. unfold iffP in t.
  rewrite t,possible_hist,line_count. split;intros [s h];exists s.
  - apply (proj2 (statements_law _ _ _ _)),h.
  - exact (proj1 (statements_law _ _ _ _) h).
Qed.

Lemma positive_charge b k w (h:In w (Given b k)) : 0<w.
Proof.
  unfold Given,selectFees in h. apply in_map_iff in h. destruct h as [e [l he]].
  destruct (proj1 (enumerate_law b k e) he) as [i [n [_ [p r]]]].
  assert (g:Lower (Report i n)=n) by exact (proj2 (entry_law i _ (proj1 p))).
  unfold entryEq in r. rewrite r,g in l. subst w. exact (proj1 p).
Qed.

Lemma inserted s u n k (hs:In s (history n)) (hu:In u (history k)) d (hd:d<=1) :
    In (s++d::u) (history (n+(k+1))).
Proof.
  destruct (proj1 (shapes_law n s) hs) as [a b]. destruct (proj1 (shapes_law k u) hu) as [c f].
  apply (proj2 (shapes_law _ _)).
  unfold eqN,total in *. split;[rewrite length_app;cbn [length];lia|].
  intros y g. apply in_app_iff in g. destruct g as [e|e];[apply b,e|].
  exact (proj2 (bit_split _ _) (conj hd f) y e).
Qed.

Lemma price_flip (s a:Row) (p:length s=length a) w z u :
    assess (a++w::z) (s++1::u)=w+assess (a++w::z) (s++0::u).
Proof.
  revert s p. induction a as [|i a ih];intros [|y s] p;cbn [length] in p;try discriminate.
  - change (2*w+assess z u=w+(w+assess z u)). lia.
  - specialize (ih s ltac:(lia)). cbn [app assess]. lia.
Qed.

Theorem difference_law : DifferenceLaw.
Proof.
  intros b k a w z s u h hs hu. change (Given b k=a++w::z) in h.
  pose proof (line_count b k) as p. rewrite h,length_app in p. cbn [length] in p.
  replace (S (length z)) with (length z+1) in p by lia.
  unfold Replies,Bill. rewrite <-p,h.
  split;[apply (inserted _ _ _ _ hs hu);unfold zero;lia|].
  split;[apply (inserted _ _ _ _ hs hu);unfold one;lia|]. split.
  - apply (positive_charge b k w). rewrite h. apply in_app_iff. right. left. reflexivity.
  - exact (price_flip s a (proj1 (proj1 (shapes_law _ _) hs)) _ _ _).
Qed.

Theorem forty_two_law : FortyTwoLaw.
Proof.
  split;[change (512<2450);lia|]. split;reflexivity.
Qed.
