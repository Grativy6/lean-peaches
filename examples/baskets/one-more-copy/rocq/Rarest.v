From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile.

Definition AtType : View -> nat -> Mark :=
fun w x i => sameN (w i) (successor x)
.

Definition Multiplicity : nat -> View -> nat -> nat :=
fun n w x => size n (AtType w x)
.

Definition Present : nat -> nat -> View -> nat -> Prop :=
fun k n w x => both (ltN x k) (ltN zero (Multiplicity n w x))
.

Definition Exposed : nat -> nat -> View -> Mark -> nat -> Prop :=
fun k n w l x => both (Present k n w x) (eqB (Skip n w l x) lit)
.

Definition Secure : View -> Mark -> nat -> Mark :=
fun w l x i => orB (l i) (AtType w x i)
.

Definition AllowOpen : View -> bool -> nat -> Mark :=
fun w h x i => andB (notB (AtType w x i)) (orB h (Good w i))
.

Definition Alarm : bool -> nat :=
fun h => choose h Seven two
.

Definition Charge : nat -> View -> bool -> nat -> nat :=
fun n w h x => addN (Multiplicity n w x) (choose h zero (Bad n w))
.

Definition Limit : nat -> View -> bool -> nat -> Prop :=
fun n w h p => both (leN p n) (implies (eqB h lit) (ltN p (Bad n w)))
.

Definition Route : nat -> nat -> View -> bool -> nat -> nat -> Prop :=
fun k n w h x p => both (Present k n w x)
   (both (leN (Charge n w h x) p) (both (leN p (Missing k n w)) (Limit n w h p)))
.

Definition Band : nat -> nat -> View -> bool -> nat -> Prop :=
fun k n w h p => someN (fun x => Route k n w h x p)
.

Definition Within : nat -> nat -> View -> bool -> nat -> nat -> Prop :=
fun k n w h p a => someRead (fun l => someN (fun i => someN (fun j =>
  both (Run k n w lit (Alarm h) l i j) (both (leN i p) (leN j a)))))
.

Definition Mix : nat -> nat -> View -> bool -> nat -> nat -> Prop :=
fun k n w h p a => someRead (fun l => Run k n w lit (Alarm h) l p a)
.

Definition PossibleKind : nat -> nat -> View -> bool -> nat -> Prop :=
fun k n w h x => Route k n w h x (Charge n w h x)
.

Definition Lightest : nat -> nat -> View -> nat -> Prop :=
fun k n w x => both (Present k n w x)
  (allN (fun y => implies (Present k n w y) (leN (Multiplicity n w x) (Multiplicity n w y))))
.

Definition Qualifies : nat -> nat -> View -> nat -> Prop :=
fun k n w x => both (Present k n w x)
   (both (ltN (Multiplicity n w x) (Bad n w))
    (leN (addN (Multiplicity n w x) (Bad n w)) (Missing k n w)))
.

Definition AllClear : nat -> nat -> View -> Prop :=
fun k n w => both (Stock k n w) (someN (fun x => Qualifies k n w x))
.

Definition DoubleCopy : View :=
fun i => choose (below i two) zero (choose (below i four) one five)
.

Definition Ceiling : nat -> nat -> View -> bool -> nat :=
fun k n w h => least (Missing k n w) (choose h (minus (Bad n w) one) n)
.

Definition Spend : nat -> nat -> View -> bool -> nat -> nat :=
fun k n w h p => least p (Ceiling k n w h)
.

Definition CountLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x =>
  iffP (Present k n w x) (both (ltN x k) (eqB (Skip n w AllSlots x) off))))))
.

Definition ExposeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l =>
  iffP (ltN (Missing k n w) (Gaps k n w l))
    (someN (fun x => Exposed k n w l x))))))
.

Definition SecureLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun x =>
  implies (Exposed k n w l x)
   (both (eqN (Free n l) (addN (Multiplicity n w x) (Free n (Secure w l x))))
    (both (eqN (Gaps k n w l) (successor (Gaps k n w (Secure w l x))))
     (eqB (Blocked n w l) (Blocked n w (Secure w l x))))))))))
.

Definition SpaceLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => eachMark (fun l => allN (fun x =>
  implies (Exposed k n w l x)
   (leN (addN (Gaps k n w l) (Charge n w (Blocked n w l) x))
     (successor (addN (Free n l) (Missing k n w)))))))))
.

Definition SourceLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => eachMark (fun l => allN (fun p => allN (fun a =>
  implies (Run k n w lit (Alarm h) l p a)
   (both (someN (fun x => Exposed k n w l x))
    (both (leN (Missing k n w) (addN p a)) (Limit n w h p))))))))))
.

Definition ChargeLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => eachMark (fun l => allN (fun p => allN (fun a => allN (fun x =>
  implies (Run k n w lit (Alarm h) l p a)
   (implies (Exposed k n w l x)
     (Route k n w h x (least p (Missing k n w))))))))))))
.

Definition OpenLaw : Prop :=
allN (fun n => allMap (fun w => allB (fun h => allN (fun x =>
  eqN (Free n (AllowOpen w h x)) (Charge n w h x)))))
.

Definition BuildLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => allN (fun x => allN (fun p =>
  implies (Route k n w h x p)
   (someRead (fun l => both (Run k n w lit (Alarm h) l p (minus (Missing k n w) p))
     (both (Exposed k n w l x) (eqN (Free n l) p))))))))))
.

Definition BandLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => allN (fun p => allN (fun a =>
  iffP (both (Mix k n w h p a) (eqN (addN p a) (Missing k n w)))
    (both (Band k n w h p) (eqN (addN p a) (Missing k n w)))))))))
.

Definition WithinLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h => allN (fun p => allN (fun a =>
  iffP (Within k n w h p a)
    (someN (fun i => both (Band k n w h i) (both (leN i p) (leN (Missing k n w) (addN i a)))))))))))
.

Definition ReachLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allB (fun h =>
  iffP (Reach k n w lit (Alarm h)) (someN (fun x => PossibleKind k n w h x))))))
.

Definition SevenLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (Reach k n w lit Seven)
    (someN (fun x => both (Present k n w x)
     (both (ltN (Multiplicity n w x) (Bad n w)) (leN (Multiplicity n w x) (Missing k n w))))))))
.

Definition TwoLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (Reach k n w lit two)
    (someN (fun x => both (Present k n w x)
     (leN (addN (Multiplicity n w x) (Bad n w)) (Missing k n w)))))))
.

Definition NineLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (Reach k n w lit Nine)
   (both (ltN zero (Bad n w)) (both (ltN (Bad n w) (Missing k n w))
      (leN (addN (addN k (Bad n w)) two) (addN n (Missing k n w))))))))
.

Definition FullLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (EveryCode k n w lit) (AllClear k n w))))
.

Definition RareLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h => allN (fun p =>
  implies (Lightest k n w x) (iffP (Band k n w h p) (Route k n w h x p))))))))
.

Definition FloorLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h =>
  implies (Lightest k n w x) (implies (Reach k n w lit (Alarm h))
   (both (Mix k n w h (Charge n w h x) (minus (Missing k n w) (Charge n w h x)))
     (allN (fun p => allN (fun a => implies (Mix k n w h p a) (leN (Charge n w h x) p)))))))))))
.

Definition RarestLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x =>
  implies (Lightest k n w x)
    (iffP (EveryCode k n w lit) (both (Stock k n w) (Qualifies k n w x)))))))
.

Definition ExistLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  iffP (ltN (Missing k n w) k)
   (someN (fun x => Lightest k n w x)))))
.

Definition IntervalLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h => allN (fun p =>
  implies (Lightest k n w x)
   (iffP (Band k n w h p)
      (both (leN (Charge n w h x) p) (leN p (Ceiling k n w h))))))))))
.

Definition BudgetLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w => allN (fun x => allB (fun h => allN (fun p => allN (fun a =>
  implies (Lightest k n w x)
   (iffP (Within k n w h p a)
       (both (leN (Charge n w h x) (Spend k n w h p))
             (leN (Missing k n w) (addN (Spend k n w h p) a)))))))))))
.

Definition EmptyLaw : Prop :=
allN (fun k => allN (fun n => allMap (fun w =>
  implies (eqN (Missing k n w) k)
   (allB (fun h => deny (Reach k n w lit (Alarm h)))))))
.

Definition ExampleLaw : Prop :=
both (EveryCode four five (OneWitness four) lit)
    (both (EveryCode four five DoubleCopy off)
      (both (deny (Reach four five DoubleCopy lit two)) (deny (Reach four five DoubleCopy lit Seven))))
.

Lemma nonzero n s : 0<size n s <-> exists i,i<n /\ s i=true.
Proof.
  split.
  - intro p. destruct (read_rank n s 0 p) as [i [g [h _]]]. exists i. split;assumption.
  - intros [i [l y]]. pose proof (rank_lt _ _ _ l y). lia.
Qed.

Lemma at_iff w x i : AtType w x i=true <-> w i=S x.
Proof. apply Nat.eqb_eq. Qed.

Theorem count_law : CountLaw.
Proof.
  intros k n w x. split.
  - intros [h y]. destruct (proj1 (nonzero _ _) y) as [i [g v]].
    split;[exact h|]. apply missing_law. exists i. split;[exact g|]. split;[reflexivity|apply at_iff;exact v].
  - intros [h y]. destruct (proj1 (missing_law _ _ _ _) y) as [i [g [_ v]]].
    split;[exact h|]. apply nonzero. exists i. split;[exact g|apply at_iff;exact v].
Qed.

Theorem expose_law : ExposeLaw.
Proof.
  intros k n w l. pose (gap:=Skip n w l). pose (old:=Skip n w AllSlots).
  assert (sub:EveryQuote.Sub k old gap).
  { intros x g y. apply (skip_mono n w l AllSlots);[intros j u z;reflexivity|exact y]. }
  pose proof (diff _ _ _ sub) as cnt. split.
  - intro gt. change (size k old<size k gap) in gt.
    assert (pos:0<size k (fun x => gap x && negb (old x))) by lia.
    destruct (proj1 (nonzero _ _) pos) as [x [h y]].
    destruct (proj1 (Bool.andb_true_iff _ _) y) as [a b].
    exists x. split;[apply count_law|exact a]. split;[exact h|apply Bool.negb_true_iff;exact b].
  - intros [x [p y]]. destruct (proj1 (count_law _ _ _ _) p) as [h v].
    assert (pos:0<size k (fun a => gap a && negb (old a))).
    { apply nonzero. exists x. split;[exact h|]. apply Bool.andb_true_iff.
      split;[exact y|apply Bool.negb_true_iff;exact v]. }
    change (size k old<size k gap). lia.
Qed.

Lemma unseen n w x l (e:Skip n w l x=true) i (g:i<n)
    (v:AtType w x i=true) : l i=false.
Proof.
  destruct (l i) eqn:y;[|reflexivity].
  assert (h:Skip n w l x=false).
  { apply missing_law. exists i. split;[exact g|]. split;[exact y|apply at_iff;exact v]. }
  congruence.
Qed.

Lemma union_size (s t:Mark) n (h:forall i,i<n -> t i=true -> s i=false) :
    size n (fun i => s i || t i)=size n s+size n t.
Proof.
  induction n as [|n ih];[reflexivity|].
  specialize (ih (fun i l => h i ltac:(lia))).
  specialize (h n (Nat.lt_succ_diag_r _)).
  cbn [size]. destruct (s n),(t n);cbn;try lia;congruence.
Qed.

Lemma mark_at n w l x y (ne:y<>x) :
    Skip n w (Secure w l x) y=Skip n w l y.
Proof.
  assert (same:Skip n w (Secure w l x) y=false <-> Skip n w l y=false).
  { split;intro yes;destruct (proj1 (missing_law _ _ _ _) yes) as [i [g [v e]]].
    - destruct (proj1 (Bool.orb_true_iff _ _) v) as [a|a].
      + apply missing_law. exists i. split;[exact g|]. split;assumption.
      + apply at_iff in a. change (w i=S y) in e. lia.
    - apply missing_law. exists i. split;[exact g|]. split;[apply Bool.orb_true_iff;left|];assumption. }
  destruct (Skip n w (Secure w l x) y),(Skip n w l y);intuition congruence.
Qed.

Lemma has_type k n w x (p:Present k n w x) :
    Skip n w AllSlots x=false.
Proof. exact (proj2 (proj1 (count_law k n w x) p)). Qed.

Lemma eq_any n (s t:Mark) (e:forall i,i<n -> s i=t i) :
    anyIndex n s=anyIndex n t.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [anyIndex].
  rewrite e,ih;[reflexivity|intros;apply e;lia|lia].
Qed.

Theorem secure_law : SecureLaw.
Proof.
  intros k n w l x [p on].
  assert (inc:size n (Secure w l x)=size n l+Multiplicity n w x).
  { apply union_size. exact (unseen n w x l on). }
  pose proof (bounded n (Secure w l x)) as bound.
  assert (b:Skip n w (Secure w l x) x=false).
  { destruct (proj1 (missing_law _ _ _ _) (has_type k n w x p)) as [i [g [_ t]]].
    apply missing_law. exists i. split;[exact g|]. split;[|exact t].
    apply Bool.orb_true_iff. right. apply at_iff. exact t. }
  assert (m:Gaps k n w l=size k (Tighten (Skip n w (Secure w l x)) x)).
  { apply sizes. intros i h. destruct (Nat.eq_dec i x) as [e|e].
    - subst i. unfold Tighten,orB,sameN. rewrite Nat.eqb_refl,Bool.orb_true_r. exact on.
    - unfold Tighten,orB,sameN. rewrite (mark_at n w l x i e),(proj2 (Nat.eqb_neq x i) ltac:(lia)),Bool.orb_false_r.
      reflexivity. }
  split;[unfold eqN,Free,addN,minus;lia|]. split.
  - unfold eqN,successor. rewrite m,(toggle_size k x _ (proj1 p) b). unfold Gaps. lia.
  - unfold eqB,Blocked. apply eq_any. intros i g.
    unfold Secure,andB,orB. destruct (AtType w x i) eqn:y.
    + apply at_iff in y. assert (z:Wrong w i=false) by
        (unfold Wrong,sameN,zero;apply Nat.eqb_neq;lia).
      rewrite z. destruct (l i);reflexivity.
    + rewrite Bool.orb_false_r. reflexivity.
Qed.

Theorem space_law : SpaceLaw.
Proof.
  intros k n w l x p. destruct (secure_law k n w l x p) as [step [one1 same]].
  unfold eqN,addN,successor in step,one1.
  destruct (Blocked n w l) eqn:hit.
  - pose proof (gap_law k n w (Secure w l x)) as y.
    change (Gaps k n w l+(Multiplicity n w x+0)<=S (Free n l+Missing k n w)).
    unfold leN,addN in y. lia.
  - assert (safe:Safe n w (Secure w l x)).
    { apply block_law. symmetry. exact same. }
    pose proof (room_law k n w (Secure w l x) safe) as y.
    change (Gaps k n w l+(Multiplicity n w x+Bad n w)<=S (Free n l+Missing k n w)).
    unfold leN,addN in y. lia.
Qed.

Lemma signals k n w h l p a (r:Run k n w lit (Alarm h) l p a) :
    Blocked n w l=h /\ Free n l+a<Gaps k n w l /\ (p<Bad n w <-> h=true) /\
    Missing k n w<=p+a.
Proof.
  assert (eq:Alarm h=Pack h lit h off) by (destruct h;reflexivity).
  destruct (proj1 (decode_law k n w l p a h lit h off) (eq_trans (proj2 r) eq)) as [b [x [y z]]].
  unfold eqB,below,addN,lit,off in x,y,z. apply Nat.ltb_lt in x. apply Nat.ltb_ge in z.
  split;[exact b|]. split;[exact x|]. split;[rewrite <-y;apply iff_sym,Nat.ltb_lt|exact z].
Qed.

Theorem source_law : SourceLaw.
Proof.
  intros k n w h l p a r. destruct (signals _ _ _ _ _ _ _ r) as [_ [space [short total]]].
  assert (cap:p<=Free n l) by exact (proj2 (proj2 (proj1 r)) eq_refl).
  split;[apply expose_law;unfold ltN;lia|].
  split;[exact total|]. split;[exact (proj1 (proj1 r))|exact (proj2 short)].
Qed.

Theorem charge_law : ChargeLaw.
Proof.
  intros k n w h l p a x r y. destruct (signals _ _ _ _ _ _ _ r) as [same [space [short total]]].
  pose proof (space_law _ _ _ _ _ y) as lower. rewrite same in lower.
  unfold leN,addN,successor in lower.
  assert (pn:p<=n) by exact (proj1 (proj1 r)).
  assert (cap:p<=Free n l) by exact (proj2 (proj2 (proj1 r)) eq_refl).
  unfold Route,Limit,both,leN,least. split;[exact (proj1 y)|].
  split;[lia|]. split;[lia|]. split;[lia|].
  intro e. apply (Nat.le_lt_trans _ p _);[apply Nat.le_min_l|apply short;exact e].
Qed.

Lemma free_count n l : Free n l=size n (fun i => negb (l i)).
Proof. pose proof (complement n l). unfold Free,minus. lia. Qed.

Theorem open_law : OpenLaw.
Proof.
  intros n w h x.
  assert (apart:forall i,i<n -> Wrong w i=true -> AtType w x i=false).
  { intros i r bad. unfold Wrong,sameN,zero in bad. apply Nat.eqb_eq in bad.
    unfold AtType,sameN,successor. apply Nat.eqb_neq. lia. }
  pose proof (union_size (AtType w x) (Wrong w) n apart) as u.
  unfold eqN,Charge,Multiplicity. rewrite free_count. destruct h.
  - unfold addN,choose,zero. rewrite Nat.add_0_r. apply sizes. intros i l.
    unfold AllowOpen,andB,notB,orB. destruct (AtType w x i);reflexivity.
  - refine (eq_trans _ u). apply sizes. intros i l.
    change (negb (negb (AtType w x i) && (false || negb (Wrong w i)))=(AtType w x i || Wrong w i)).
    destruct (AtType w x i),(Wrong w i);reflexivity.
Qed.

Lemma pick_open n p t (l:Free n t<=p) (g:p<=n) :
    exists v,EveryQuote.Sub n v t /\ Free n v=p.
Proof.
  exists (initial t (n-p)). split.
  - intros i h x. exact (proj1 (proj1 (Bool.andb_true_iff _ _) x)).
  - change (n-size n (initial t (n-p))=p).
    rewrite initial_count. unfold Free,minus in l. lia.
Qed.

Lemma open_skip n w h x : Skip n w (AllowOpen w h x) x=true.
Proof.
  destruct (Skip n w (AllowOpen w h x) x) eqn:e;[reflexivity|].
  destruct (proj1 (missing_law _ _ _ _) e) as [i [_ [a b]]].
  pose proof (proj2 (at_iff w x i) b) as on.
  pose proof (proj1 (proj1 (Bool.andb_true_iff _ _) a)) as y.
  change (negb (AtType w x i)=true) in y. rewrite on in y. discriminate.
Qed.

Lemma open_flag n w l h x p (s:EveryQuote.Sub n l (AllowOpen w h x))
    (free:Free n l=p) (limit:Limit n w h p) : Blocked n w l=h.
Proof.
  destruct h.
  - destruct (Blocked n w l) eqn:e;[reflexivity|].
    pose proof (proj1 (block_law _ _ _) e) as safe.
    assert (b:0+Bad n w<=Free n l+0) by exact (room_law 0 n w l safe).
    assert (c:p<Bad n w) by exact (proj2 limit eq_refl). lia.
  - apply block_law. intros i g on. exact (proj2 (proj1 (Bool.andb_true_iff _ _) (s i g on))).
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros k n w h x p [present [affordable [m limit]]].
  assert (budget:Free n (AllowOpen w h x)<=p) by (rewrite (open_law n w h x);assumption).
  destruct (pick_open _ _ _ budget (proj1 limit)) as [l [sub free]].
  pose proof (open_flag _ _ _ _ _ _ sub free limit) as v.
  assert (exposed:Exposed k n w l x).
  { split;[exact present|]. exact (skip_mono _ _ _ _ sub x (open_skip _ _ _ _)). }
  assert (gap:Missing k n w<Gaps k n w l).
  { apply expose_law. exists x. assumption. }
  assert (bound:Missing k n w<=k) by apply bounded.
  unfold leN in m. exists l. split;[|split;assumption]. split.
  - split;[exact (proj1 limit)|]. split;[unfold leN,minus;lia|]. intro. unfold leN. lia.
  - assert (cond:p<Bad n w <-> h=true).
    { split;[|exact (proj2 limit)]. destruct h;[intro;reflexivity|].
      change (Multiplicity n w x+Bad n w<=p) in affordable. lia. }
    assert (eq:Alarm h=Pack h true h false) by (destruct h;reflexivity).
    unfold eqN,minus. rewrite eq. apply score_at;[exact v| |exact cond|];intuition (discriminate || lia).
Qed.

Theorem band_law : BandLaw.
Proof.
  intros k n w h p a. split.
  - intros [[l r] e].
    destruct (source_law _ _ _ _ _ _ _ r) as [[x y] _].
    pose proof (charge_law _ _ _ _ _ _ _ _ r y) as q.
    assert (p1:p<=Missing k n w) by (unfold eqN,addN in e;lia).
    unfold least in q. rewrite Nat.min_l in q;[|assumption].
    split;[exists x;exact q|exact e].
  - intros [[x t] e]. destruct (build_law _ _ _ _ _ _ t) as [l [r _]].
    assert (z:minus (Missing k n w) p=a) by (unfold minus;unfold eqN,addN in e;lia).
    rewrite z in r. split;[exists l|];assumption.
Qed.

Theorem within_law : WithinLaw.
Proof.
  intros k n w h p a. split.
  - intros [l [i [j [r [s t]]]]].
    destruct (source_law _ _ _ _ _ _ _ r) as [[x e] [total _]].
    exists (least i (Missing k n w)). split;[exists x;exact (charge_law _ _ _ _ _ _ _ _ r e)|].
    unfold leN,addN in total. unfold leN in s,t. unfold leN,addN,least. split;lia.
  - intros [i [[x chosen] [small enough]]]. destruct (build_law _ _ _ _ _ _ chosen) as [l [r _]].
    exists l,i,(minus (Missing k n w) i). split;[exact r|]. split;[exact small|].
    unfold leN,addN in enough. unfold leN,minus. lia.
Qed.

Lemma cheaper k n w h y p x (r:Route k n w h y p)
    (v:Present k n w x) (e:Multiplicity n w x<=Multiplicity n w y) :
    Route k n w h x p.
Proof.
  destruct r as [_ [a b]]. split;[exact v|]. split;[|exact b].
  unfold leN,Charge,addN in a|-*. lia.
Qed.

Lemma improve k n w h x p (r:Route k n w h x p) : PossibleKind k n w h x.
Proof.
  destruct r as [v [c [m [a b]]]]. split;[exact v|].
  split;[apply Nat.le_refl|]. split;[exact (Nat.le_trans _ _ _ c m)|].
  split;[exact (Nat.le_trans _ _ _ c a)|]. intro e. exact (Nat.le_lt_trans _ _ _ c (b e)).
Qed.

Theorem reach_law : ReachLaw.
Proof.
  intros k n w h. split.
  - intros [l [p [a r]]]. destruct (source_law _ _ _ _ _ _ _ r) as [[x e] _].
    exists x. exact (improve _ _ _ _ _ _ (charge_law _ _ _ _ _ _ _ _ r e)).
  - intros [x r]. destruct (build_law _ _ _ _ _ _ r) as [l [v _]].
    exists l,(Charge n w h x),(minus (Missing k n w) (Charge n w h x)). exact v.
Qed.

Lemma possible_seven k n w x : PossibleKind k n w true x <->
    Present k n w x /\ Multiplicity n w x<Bad n w /\ Multiplicity n w x<=Missing k n w.
Proof.
  assert (e:Charge n w true x=Multiplicity n w x) by
    (change (Multiplicity n w x+0=Multiplicity n w x);lia).
  unfold PossibleKind,Route,Limit,both,leN,ltN. rewrite e. split.
  - intros [p [_ [g [_ f]]]]. exact (conj p (conj (f eq_refl) g)).
  - intros [p [f g]]. split;[exact p|]. split;[lia|]. split;[assumption|].
    split;[apply bounded|intro;exact f].
Qed.

Theorem seven_law : SevenLaw.
Proof.
  intros k n w. split.
  - intro yes. destruct (proj1 (reach_law k n w true) yes) as [x e].
    exists x. exact (proj1 (possible_seven _ _ _ _) e).
  - intros [x h]. apply (proj2 (reach_law k n w true)). exists x.
    exact (proj2 (possible_seven _ _ _ _) h).
Qed.

Lemma possible_two k n w x : PossibleKind k n w false x <->
    Present k n w x /\ Multiplicity n w x+Bad n w<=Missing k n w.
Proof.
  split.
  - intros [p [_ [g _]]]. exact (conj p g).
  - intros [p g]. split;[exact p|]. split;[apply Nat.le_refl|]. split;[exact g|].
    split;[|intro;discriminate].
    rewrite <-(open_law n w false x). unfold leN,Free,minus. lia.
Qed.

Theorem two_law : TwoLaw.
Proof.
  intros k n w. split.
  - intro yes. destruct (proj1 (reach_law k n w false) yes) as [x e].
    exists x. exact (proj1 (possible_two _ _ _ _) e).
  - intros [x h]. apply (proj2 (reach_law k n w false)). exists x.
    exact (proj2 (possible_two _ _ _ _) h).
Qed.

Theorem nine_law : NineLaw.
Proof.
  intros k n w. split.
  - intro yes. split;[|exact (WarningFile.nine_law _ _ _ _ yes)].
    destruct yes as [l [p [a [_ s]]]].
    pose proof (proj1 (proj1 (decode_law k n w l p a lit off off lit) s)) as b.
    destruct (proj1 (DecisionTime.any_ok _ _) b) as [i [r g]].
    apply nonzero. exists i. exact (conj r (proj2 (proj1 (Bool.andb_true_iff _ _) g))).
  - intros [pos [short space]]. destruct (proj1 (nonzero _ _) pos) as [i [l v]].
    assert (z:w i=0) by (apply Nat.eqb_eq;exact v).
    destruct (tighten_law k n w NoLock i l z (none_blocked _ _)) as [veto [inc _]].
    assert (slots:Free n (Tighten NoLock i)+1=n) by
      (unfold eqN,successor in inc;rewrite n_free in inc;lia).
    assert (g:Gaps k n w (Tighten NoLock i)<=k) by apply bounded.
    assert (m:Missing k n w<=k) by apply bounded.
    change (Bad n w<Missing k n w) in short.
    change (k+Bad n w+2<=n+Missing k n w) in space.
    exists (Tighten NoLock i),(Bad n w),(Missing k n w-Bad n w-1). split.
    + split;[apply bounded|]. split;[unfold leN;lia|intro;unfold leN;lia].
    + apply (score_at _ _ _ _ _ _ true false false true);[exact veto| | |];intuition (discriminate || lia).
Qed.

Theorem full_law : FullLaw.
Proof.
  intros k n w. split.
  - intro all. destruct (proj1 (gate_law _ _ _ _) all) as [twoYes [sevenYes nineYes]].
    split.
    + exact (conj (WarningFile.seven_law _ _ _ _ sevenYes) (WarningFile.nine_law _ _ _ _ nineYes)).
    + destruct (proj1 (two_law _ _ _) twoYes) as [x [u r]].
      destruct (proj1 (seven_law _ _ _) sevenYes) as [y [v [s _]]].
      change (Multiplicity n w x+Bad n w<=Missing k n w) in r.
      change (Multiplicity n w y<Bad n w) in s.
      destruct (le_dec (Multiplicity n w x) (Multiplicity n w y)) as [e|e].
      * exists x. split;[exact u|]. split;[unfold ltN;lia|exact r].
      * exists y. split;[exact v|]. split;[exact s|unfold leN,addN;lia].
  - intros [[b [m r]] [x [v [h g]]]]. apply gate_law. split.
    + apply two_law. exists x. exact (conj v g).
    + split.
      * apply seven_law. exists x. split;[exact v|]. split;[exact h|unfold leN,addN in *;lia].
      * apply nine_law. split;[exact (Nat.lt_le_trans 0 2 _ ltac:(lia) b)|]. split;assumption.
Qed.

Theorem rare_law : RareLaw.
Proof.
  intros k n w x h p light. split.
  - intros [y r]. exact (cheaper _ _ _ _ _ _ _ r (proj1 light) (proj2 light y (proj1 r))).
  - intro r. exists x. exact r.
Qed.

Theorem floor_law : FloorLaw.
Proof.
  intros k n w x h light yes. destruct (proj1 (reach_law _ _ _ _) yes) as [y t].
  pose proof (improve _ _ _ _ _ _ (cheaper _ _ _ _ _ _ _ t (proj1 light) (proj2 light y (proj1 t)))) as choice.
  destruct (build_law _ _ _ _ _ _ choice) as [l [r _]].
  split;[exists l;exact r|]. intros p a [u g].
  destruct (source_law _ _ _ _ _ _ _ g) as [[z e] _].
  pose proof (charge_law _ _ _ _ _ _ _ _ g e) as r1.
  pose proof (proj1 (proj2 (cheaper _ _ _ _ _ _ _ r1 (proj1 light) (proj2 light _ (proj1 r1))))) as y1.
  exact (Nat.le_trans _ _ _ y1 (Nat.le_min_l _ _)).
Qed.

Theorem rarest_law : RarestLaw.
Proof.
  intros k n w x light. unfold iffP. rewrite (full_law _ _ _). split.
  - intros [stock1 [y [v [r s]]]]. pose proof (proj2 light y v) as a.
    split;[exact stock1|]. split;[exact (proj1 light)|].
    split;[exact (Nat.le_lt_trans _ _ _ a r)|]. unfold leN,addN in *. lia.
  - intros [stock1 h]. split;[exact stock1|]. exists x. exact h.
Qed.

Lemma unpinned k n w : Gaps k n w NoLock=k.
Proof.
  assert (v:forall i,i<k -> Skip n w NoLock i=AllSlots i).
  { intros i bound. destruct (Skip n w NoLock i) eqn:e;[reflexivity|].
    destruct (proj1 (missing_law _ _ _ _) e) as [j [_ [f _]]]. discriminate. }
  exact (eq_trans (sizes _ _ _ v) (all_size _)).
Qed.

Lemma unshielded k n w x (present:Present k n w x) : Missing k n w<k.
Proof.
  assert (g:Missing k n w<Gaps k n w (AllowOpen w true x)).
  { apply expose_law. exists x. split;[exact present|apply open_skip]. }
  exact (Nat.lt_le_trans _ _ _ g (bounded k _)).
Qed.

Theorem exist_law : ExistLaw.
Proof.
  intros k n w. split.
  - intro missing.
    assert (g:Missing k n w<Gaps k n w NoLock) by (rewrite unpinned;exact missing).
    destruct (proj1 (expose_law _ _ _ _) g) as [y [p _]].
    assert (smallest:forall j,exists x,Present k n w x /\
        forall i,i<j -> Present k n w i -> Multiplicity n w x<=Multiplicity n w i).
    { intro j. induction j as [|j ih].
      - exists y. split;[exact p|]. intros. lia.
      - destruct ih as [x [u r]].
        assert (test:{Present k n w j /\ Multiplicity n w j<Multiplicity n w x}+
           {~(Present k n w j /\ Multiplicity n w j<Multiplicity n w x)}).
        { unfold Present,both,ltN,zero.
          destruct (lt_dec j k),(lt_dec 0 (Multiplicity n w j)),(lt_dec (Multiplicity n w j) (Multiplicity n w x));
             try (left;tauto);right;tauto. }
        destruct test as [[good less]|no].
        + exists j. split;[exact good|]. intros i l v. destruct (Nat.eq_dec i j) as [e|e];[subst;lia|].
          specialize (r i ltac:(lia) v). lia.
        + exists x. split;[exact u|]. intros i l v. destruct (Nat.eq_dec i j) as [e|e].
          * subst i. destruct (lt_dec (Multiplicity n w j) (Multiplicity n w x)) as [b|b];[exfalso;apply no;auto|lia].
          * apply r;[lia|assumption]. }
    destruct (smallest k) as [x [h r]]. exists x. split;[exact h|].
    intros i v. exact (r i (proj1 v) v).
  - intros [x [h _]]. exact (unshielded _ _ _ _ h).
Qed.

Theorem interval_law : IntervalLaw.
Proof.
  intros k n w x h p light. unfold iffP. rewrite (rare_law k n w x h p light).
  pose proof (proj1 light) as pn. assert (pos:0<Multiplicity n w x) by exact (proj2 pn).
  assert (b:Bad n w<=n) by apply bounded.
  unfold Route,Charge,Limit,Ceiling,both,leN,ltN,choose,least,eqB,lit,implies,minus,one,zero,addN.
  destruct h;cbn [Nat.add];intuition (assumption || discriminate || lia).
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros k n w x h p a light. unfold iffP. rewrite (within_law k n w h p a). split.
  - intros [i [r [g t]]]. destruct (proj1 (interval_law _ _ _ _ _ _ light) r) as [v s].
    assert (lo:i<=Spend k n w h p) by (apply Nat.min_glb;assumption).
    split;[exact (Nat.le_trans _ _ _ v lo)|]. unfold leN,addN in *. lia.
  - intros [r t]. exists (Spend k n w h p). split.
    + apply (proj2 (interval_law _ _ _ _ _ _ light)). split;[assumption|apply Nat.le_min_r].
    + split;[apply Nat.le_min_l|exact t].
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros k n w e h yes. destruct (proj1 (reach_law _ _ _ _) yes) as [x v].
  pose proof (unshielded _ _ _ _ (proj1 v)). change (Missing k n w=k) in e. lia.
Qed.

Lemma copy_count x (p:Present four five DoubleCopy x) :
    Multiplicity five DoubleCopy x=2.
Proof.
  destruct (proj1 (nonzero _ _) (proj2 p)) as [i [l yes]].
  apply at_iff in yes. assert (small:x<4) by exact (proj1 p).
  unfold DoubleCopy,below,choose,two,four,five,zero,one in yes.
  destruct (i <? 2),(i <? 4);try lia.
  assert (x=0) by lia. subst x. reflexivity.
Qed.

Theorem example_law : ExampleLaw.
Proof.
  split;[apply WarningFile.witness_law;apply Nat.le_refl|].
  split;[apply file_law;vm_compute;repeat split;lia|]. split.
  - intro h. destruct (proj1 (two_law _ _ _) h) as [x [p c]].
    change (Multiplicity five DoubleCopy x+2<=3) in c. rewrite (copy_count _ p) in c. lia.
  - intro h. destruct (proj1 (seven_law _ _ _) h) as [x [p [c _]]].
    change (Multiplicity five DoubleCopy x<2) in c. rewrite (copy_count _ p) in c. lia.
Qed.
