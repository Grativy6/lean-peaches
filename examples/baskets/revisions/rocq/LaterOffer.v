From Stdlib Require Import Arith Lia Bool.
Require Import RunNames.

Definition sixteen := 16.
Definition smaller (a b : nat) := Nat.min a b.
Definition pick := choose.
Definition wrap (i k : nat) := i mod k.
Definition someReader (p : (nat -> nat -> nat -> bool) -> Prop) := exists f, p f.

Fixpoint past (text : nat -> nat) (x i : nat) : nat :=
  match i with
  | 0 => 0
  | S j => past text x j + if Nat.eqb (text j) x then 1 else 0
  end.

Definition Eligible : nat -> nat -> nat -> nat -> Prop :=
fun n d i j => both (leN i j) (both (ltN j n) (leN j (addN i d)))
.

Definition Safe : nat -> nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n d text mark =>
  allN (fun i => allN (fun j => implies (Eligible n d i j)
    (implies (eqN (text i) (text j))
      (implies (eqN (mark i) (mark j)) (eqN i j)))))
.

Definition Knows : nat -> nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n d text mark =>
  someReader (fun read =>
    allN (fun i => allN (fun j =>
      implies (Eligible n d i j) (eqB (read j (text i) (mark i)) (sameN i j)))))
.

Definition Pressure : nat -> nat -> (nat -> nat) -> nat -> Prop :=
fun n d text slots =>
  allN (fun i => allN (fun j => allN (fun value =>
    implies (Eligible n d i j)
      (leN (past text value (successor j)) (addN (past text value i) slots)))))
.

Definition Stamp : nat -> (nat -> nat) -> nat -> nat :=
fun slots text i => wrap (past text (text i) i) slots
.

Definition Works : nat -> nat -> (nat -> nat) -> nat -> (nat -> nat) -> Prop :=
fun n d text slots mark => both (Fits n slots mark) (Knows n d text mark)
.

Definition Twice : nat -> (nat -> nat) -> Prop :=
fun n text =>
  allN (fun i => allN (fun j => allN (fun k =>
    implies (ltN i j) (implies (ltN j k) (implies (ltN k n)
      (implies (eqN (text i) (text j)) (neN (text j) (text k))))))))
.

Definition Printer : nat -> nat -> nat -> Prop :=
fun n d slots =>
  someJoin (fun print =>
    allMap (fun text => implies (Twice n text)
      (Works n d text slots (fun i => print i (text i)))))
.

Definition ReaderLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text => allMap (fun mark =>
  iffP (Knows n d text mark) (Safe n d text mark)))))
.

Definition WindowLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text => allN (fun slots =>
  iffP (someMap (fun mark => Works n d text slots mark))
    (Pressure n d text slots)))))
.

Definition OnlineLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text => allN (fun slots =>
  iffP (Works n d text slots (Stamp slots text)) (Pressure n d text slots)))))
.

Definition TwiceLaw : Prop :=
allN (fun n => allN (fun d => allMap (fun text =>
  implies (Twice n text) (Works n d text two (Stamp two text)))))
.

Definition PrinterLaw : Prop :=
allN (fun n => allN (fun d => allN (fun slots =>
  iffP (Printer n d slots)
    (leN (smaller n (successor d)) slots))))
.

Definition QuoteLaw : Prop :=
both (allMap (fun text => implies (Twice seventeen text)
    (Works seventeen sixteen text two (Stamp two text))))
  (both (Printer seventeen sixteen (power five))
    (deny (Printer seventeen sixteen (power four))))
.

Definition Return : nat -> nat :=
fun i => pick (sameN i one) one zero
.

Definition BackLaw : Prop :=
both (Works three two Return two (Stamp two Return))
  (deny (Knows three two Return (fun i => wrap i two)))
.

Definition AgeLaw : Prop :=
allN (fun slots => implies (ltN zero slots)
  (deny (Knows (successor slots) slots (fun _i => zero)
    (Stamp slots (fun _i => zero)))))
.

Definition NecessaryLaw : Prop :=
allN (fun n => allN (fun d => allN (fun slots =>
  implies (ltN one n) (implies (ltN zero d)
    (iffP (allMap (fun text => implies (Twice n text)
      (someMap (fun mark => Works n d text slots mark))))
      (leN two slots))))))
.

Theorem reader_law : ReaderLaw.
Proof.
  intros n d text mark. split.
  - intros [read h] i j step e f.
    assert (jj : Eligible n d j j).
    { unfold Eligible, both, ltN, leN, addN in *. lia. }
    pose proof (h i j step) as a. pose proof (h j j jj) as b.
    unfold eqB, sameN in a,b. unfold eqN in e,f |- *.
    rewrite Nat.eqb_refl in b. rewrite e,f,b in a. symmetry in a. now apply Nat.eqb_eq.
  - intro safe. exists (fun j x k => Nat.eqb x (text j) && Nat.eqb k (mark j)).
    intros i j h. unfold eqB,sameN. destruct (Nat.eqb_spec i j) as [e|e].
    + subst i. now rewrite !Nat.eqb_refl.
    + destruct (Nat.eqb_spec (text i) (text j)) as [a|a]; [|reflexivity].
      destruct (Nat.eqb_spec (mark i) (mark j)) as [b|b]; [|reflexivity].
      exfalso. apply e. exact (safe i j h a b).
Qed.

Lemma growth (text : nat -> nat) (x i j : nat) (order : i <= j) :
    past text x i <= past text x j.
Proof.
  induction j as [|j ih].
  - assert (i=0) by lia. subst. reflexivity.
  - destruct (Nat.eq_dec i (S j)) as [e|ne]; [subst; reflexivity|].
    specialize (ih ltac:(lia)). cbn [past]. lia.
Qed.

Lemma different_marks (k i j : nat) (less : i < j) (short : j < i+k) :
    wrap i k <> wrap j k.
Proof.
  unfold wrap. intro eq.
  assert (kp : k<>0) by lia.
  pose proof (Nat.div_mod i k kp).
  pose proof (Nat.div_mod j k kp).
  destruct (Nat.le_gt_cases (j/k) (i/k)) as [le|gt].
  - pose proof (Nat.mul_le_mono_l _ _ k le). lia.
  - pose proof (Nat.mul_le_mono_l _ _ k gt) as q.
    rewrite Nat.mul_succ_r in q. lia.
Qed.

Theorem price_at_position (n d : nat) (text : nat -> nat) (k : nat)
    (good : Pressure n d text k) : Works n d text k (Stamp k text).
Proof.
  split.
  - intros i hi. unfold ltN,Stamp,wrap. apply Nat.mod_upper_bound.
    assert (ok : Eligible n d i i) by
      (unfold Eligible,both,leN,addN,ltN in *;lia).
    pose proof (good i i (text i) ok) as bound.
    unfold leN, successor, addN in bound. cbn [past] in bound.
    rewrite Nat.eqb_refl in bound. lia.
  - apply (proj2 (reader_law _ _ _ _)).
    intros i j h same equal. destruct h as [l [t q]].
    unfold leN in l,q. unfold ltN in t. unfold addN in q.
    unfold eqN in same,equal |- *.
    destruct (Nat.eq_dec i j) as [e|ne]; [exact e|].
    unfold Stamp in equal. rewrite <- same in equal.
    pose proof (growth text (text i) (S i) j ltac:(lia)) as inc.
    pose proof (good i j (text i) (conj l (conj t q))) as bound.
    unfold leN,successor,addN in bound.
    cbn [past] in inc,bound. rewrite Nat.eqb_refl in inc.
    rewrite <- same, Nat.eqb_refl in bound.
    exfalso. apply (different_marks k (past text (text i) i) (past text (text i) j)); (lia || assumption).
Qed.

Fixpoint locate (text : nat -> nat) (x rank t : nat) : nat :=
  match t with
  | 0 => 0
  | S j => if rank <? past text x j then locate text x rank j else j
  end.

Lemma hit (text : nat -> nat) (x r t : nat) (lt : r < past text x t) :
    let i := locate text x r t in i < t /\ text i = x /\ past text x i = r.
Proof.
  induction t as [|t ih].
  - cbn [past] in lt. lia.
  - cbn [locate]. destruct (Nat.ltb_spec0 r (past text x t)) as [yes|no].
    + destruct (ih yes) as [h1 h2]. split; [lia|exact h2].
    + cbn [past] in lt. destruct (Nat.eqb_spec (text t) x); intuition lia.
Qed.

Theorem price_forced (n d : nat) (text : nat -> nat) (k : nat) (mark : nat -> nat)
    (h : Works n d text k mark) : Pressure n d text k.
Proof.
  destruct h as [fits known]. pose proof (proj1 (reader_law _ _ _ _) known) as safe.
  intros a b x [l [r span]].
  unfold leN,ltN,addN in l,r,span. unfold leN,successor,addN.
  set (start := past text x a).
  set (room := past text x (S b)-start).
  set (ix := fun t => locate text x (start+t) (S b)).
  assert (positions : forall t, t < room -> a <= ix t /\ ix t <= b /\
            text (ix t) = x /\ past text x (ix t) = start+t).
  { intros t ht. destruct (hit text x (start+t) (S b) ltac:(unfold room in ht;lia))
       as [hb [e eq]]. unfold ix.
    split; [|split; [lia|now split]].
    destruct (Nat.le_gt_cases a (locate text x (start+t) (S b))) as [le|gt]; [assumption|].
    pose proof (growth text x _ a gt) as fail.
    cbn [past] in fail. rewrite e,Nat.eqb_refl in fail. fold start in fail. lia. }
  assert (injective : Separate room (fun t => mark (ix t))).
  { intros i j hi hj e. unfold eqN in e |- *.
    destruct (positions i hi) as [ai [bi [xi pi]]].
    destruct (positions j hj) as [aj [bj [xj pj]]].
    assert (order : forall u v, a <= u -> u <= v -> v <= b ->
             text u = x -> text v = x -> mark u = mark v -> u=v).
    { intros u v u0 uv v0 ux vx me. apply safe.
      - unfold Eligible,both,leN,ltN,addN. lia.
      - unfold eqN. congruence.
      - exact me. }
    assert (ix i = ix j).
    { destruct (Nat.le_ge_cases (ix i) (ix j)).
      - apply order; assumption.
      - symmetry. apply order; (assumption || congruence). }
    rewrite H in pi. lia. }
  assert (bound : room <= k).
  { apply (proj1 (capacity_law _ _)). exists (fun i => mark (ix i)). split.
    - intros i hi. apply fits. unfold ltN.
      destruct (positions i hi) as [_ [bi _]]. lia.
    - exact (proj2 (label_law _ _) injective). }
  unfold room in bound. lia.
Qed.

Theorem window_law : WindowLaw.
Proof.
  intros n d text k. split.
  - intros [mark h]. exact (price_forced n d text k mark h).
  - intro h. exists (Stamp k text). exact (price_at_position _ _ _ _ h).
Qed.

Theorem online_law : OnlineLaw.
Proof.
  intros n d text k.
  exact (conj (price_forced n d text k _) (price_at_position n d text k)).
Qed.

Lemma sparse (n d : nat) (text : nat -> nat) (h : Twice n text) :
    Pressure n d text 2.
Proof.
  intros i j x [_ [bound _]]. unfold ltN in bound.
  unfold leN,successor,addN.
  destruct (Nat.le_gt_cases (past text x (S j)) (past text x i + 2)) as [ok|large];
      [exact ok|].
  set (p := fun a => locate text x a (S j)).
  assert (spots : forall a, a <= 2 ->
           p a < S j /\ text (p a) = x /\ past text x (p a) = a).
  { intros a ha. exact (hit text x a (S j) ltac:(lia)). }
  destruct (spots 0 ltac:(lia)) as [a [ea ra]].
  destruct (spots 1 ltac:(lia)) as [b [eb rb]].
  destruct (spots 2 ltac:(lia)) as [c [ec rc]].
  assert (ab : p 0 < p 1).
  { destruct (Nat.lt_ge_cases (p 0) (p 1)); [assumption|].
    pose proof (growth text x (p 1) (p 0) ltac:(lia)). lia. }
  assert (bc : p 1 < p 2).
  { destruct (Nat.lt_ge_cases (p 1) (p 2)); [assumption|].
    pose proof (growth text x (p 2) (p 1) ltac:(lia)). lia. }
  exfalso. exact (h (p 0) (p 1) (p 2) ab bc ltac:(unfold ltN;lia)
     (eq_trans ea (eq_sym eb)) (eq_trans eb (eq_sym ec))).
Qed.

Theorem twice_law : TwiceLaw.
Proof.
  intros n d text t.
  exact (price_at_position n d text 2 (sparse n d text t)).
Qed.

Definition spike (a b i : nat) : nat := if (i =? a) || (i =? b) then 0 else S i.

Lemma two_spots (a b n : nat) : Twice n (spike a b).
Proof.
  intros i j k x y _.
  unfold ltN in x,y. unfold implies,eqN,neN,spike.
  destruct (Nat.eqb_spec i a), (Nat.eqb_spec j a), (Nat.eqb_spec k a),
    (Nat.eqb_spec i b), (Nat.eqb_spec j b), (Nat.eqb_spec k b); cbn; lia.
Qed.

Theorem printer_law : PrinterLaw.
Proof.
  intros n d slots. unfold leN,smaller,successor. split.
  - intros [print h].
    set (m:=Nat.min n (S d)).
    assert (fits : Fits m slots (fun i => print i 0)).
    { intros i hi. unfold ltN,m in hi.
      pose proof (proj1 (h _ (two_spots i i n)) i ltac:(unfold ltN;lia)) as p.
      unfold spike in p. rewrite Nat.eqb_refl in p. exact p. }
    assert (earlier : forall i j, i < m -> j < m -> i <= j ->
             print i 0 = print j 0 -> i=j).
    { intros i j hi hj le eq.
      pose proof (proj1 (reader_law _ _ _ _) (proj2 (h _ (two_spots i j n)))) as good.
      assert (ei : spike i j i = 0) by (unfold spike; rewrite Nat.eqb_refl; reflexivity).
      assert (ej : spike i j j = 0) by (unfold spike; rewrite Nat.eqb_refl,orb_true_r; reflexivity).
      apply good.
      - unfold Eligible,both,leN,ltN,addN. unfold m in hi,hj. lia.
      - unfold eqN. congruence.
      - unfold eqN. now rewrite ei,ej. }
    apply (proj1 (capacity_law m slots)).
    exists (fun i => print i 0). split; [exact fits|].
    apply (proj2 (label_law _ _)). intros i j hi hj e.
    unfold eqN in e |- *. destruct (Nat.le_ge_cases i j).
    + exact (earlier i j hi hj ltac:(lia) e).
    + symmetry. exact (earlier j i hj hi ltac:(lia) (eq_sym e)).
  - intro enough. exists (fun i _ => wrap i slots). intros text _.
    split.
    + intros i hi. unfold ltN in hi |- *. unfold wrap. apply Nat.mod_upper_bound. lia.
    + apply (proj2 (reader_law _ _ _ _)).
      intros i j [l [r u]] _ e. unfold leN,ltN,addN in l,r,u. unfold eqN in *.
      destruct (Nat.eq_dec i j) as [ok|bad]; [exact ok|].
      exfalso. apply (different_marks slots i j); (lia || assumption).
Qed.

Theorem quote_law : QuoteLaw.
Proof.
  split; [exact (twice_law 17 16)|]. split.
  - apply (proj2 (printer_law _ _ _)). change (17<=32). lia.
  - intro h. pose proof (proj1 (printer_law _ _ _) h) as bad.
    change (17<=16) in bad. lia.
Qed.

Theorem back_law : BackLaw.
Proof.
  split.
  - apply (twice_law 3 2 Return).
    intros i j k a b c. unfold ltN in a,b,c.
    assert (i=0) by lia. assert (j=1) by lia. subst i j. discriminate.
  - intro h.
    assert (step : Eligible 3 2 0 2) by (unfold Eligible,leN,ltN,addN,both;lia).
    pose proof (proj1 (reader_law 3 2 Return _) h 0 2 step eq_refl eq_refl) as bad.
    discriminate.
Qed.

Theorem age_law : AgeLaw.
Proof.
  intros k hk h. unfold ltN,zero in hk.
  assert (tally : forall i, past (fun _ => zero) zero i = i).
  { induction i as [|i ih]; [reflexivity|]. cbn [past zero Nat.eqb]. lia. }
  assert (step : Eligible (S k) k 0 k) by (unfold Eligible,leN,ltN,addN,both;lia).
  assert (eq : Stamp k (fun _ => zero) 0 = Stamp k (fun _ => zero) k).
  { unfold Stamp,wrap. rewrite !tally.
    rewrite (Nat.mod_small 0 k hk).
    pose proof (Nat.div_mod k k ltac:(lia)) as a.
    pose proof (Nat.mod_upper_bound k k ltac:(lia)) as b.
    destruct (Nat.eq_dec (k/k) 0) as [e|e].
    - rewrite e,Nat.mul_0_r in a. lia.
    - pose proof (Nat.mul_le_mono_l 1 (k/k) k ltac:(lia)). rewrite Nat.mul_1_r in H. lia. }
  pose proof (proj1 (reader_law _ _ _ _) h 0 k step eq_refl eq) as bad.
  unfold eqN in bad. lia.
Qed.

Theorem necessary_law : NecessaryLaw.
Proof.
  intros n d slots hn hd. unfold ltN,one,zero in hn,hd. split.
  - intro all. destruct (all _ (two_spots 0 1 n)) as [mark [cost ok]].
    pose proof (cost 0 ltac:(unfold ltN;lia)) as lo. pose proof (cost 1 hn) as hi.
    assert (ne : mark 0 <> mark 1).
    { intro e. assert (step : Eligible n d 0 1) by (unfold Eligible,leN,ltN,addN,both;lia).
      pose proof (proj1 (reader_law _ _ _ _) ok 0 1 step eq_refl e) as bad.
      discriminate. }
    unfold ltN in lo,hi. unfold leN,two. lia.
  - intros cap text good. destruct (twice_law n d text good) as [fit known].
    exists (Stamp two text). split; [|exact known].
    intros i hi. exact (Nat.lt_le_trans _ _ _ (fit i hi) cap).
Qed.
