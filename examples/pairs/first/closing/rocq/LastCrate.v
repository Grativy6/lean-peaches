From Stdlib Require Import List Arith Bool Lia PeanoNat Classical_Prop.
Import ListNotations.

Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition implies (p q : Prop) := p -> q.
Definition deny (p : Prop) := ~ p.
Definition allN (p : nat -> Prop) := forall i, p i.
Definition positive i := 0 < i.
Definition more := S.
Definition smaller := Nat.min.
Definition eqN (i j : nat) := i = j.
Definition leN (i j : nat) := i <= j.
Definition mulN := Nat.mul.
Definition minus := Nat.sub.

Definition Book := list nat.
Inductive kept : Book -> Book -> Prop :=
| empty : kept [] []
| lose : forall i x y, kept x y -> kept (i::x) y
| retain : forall i x y, kept x y -> kept (i::x) (i::y).
Definition feasible d x y := NoDup x /\ kept x y /\ length x <= length y + d.
Definition BookSize d m :=
  exists (mark : Book -> nat) (read : Book -> nat -> bool),
    (forall x, mark x < m) /\
    forall x y, feasible d x y -> (read y (mark x) = true <-> x = y).

Definition Batch := list bool.
Definition Report := list (option bool).
Inductive truth : Batch -> Report -> Prop :=
| finish : truth [] []
| reveal : forall b x r, truth x r -> truth (b::x) (Some b::r)
| hide : forall b x r, truth x r -> truth (b::x) (None::r).
Definition eachBatch (p : Batch -> Prop) := forall x, p x.
Definition eachReport (p : Report -> Prop) := forall r, p r.
Definition size (x : Batch) := length x.
Definition passes (x : Batch) := count_occ Bool.bool_dec x true.
Definition fails (x : Batch) := count_occ Bool.bool_dec x false.
Definition optEq (x y : option bool) : {x=y}+{x<>y}.
Proof. decide equality; apply Bool.bool_dec. Defined.
Definition wins (r : Report) := count_occ optEq r (Some true).
Definition losses (r : Report) := count_occ optEq r (Some false).
Definition gaps (r : Report) := count_occ optEq r None.
Definition shown (r : Report) := wins r + losses r.
Definition valid n k x r := size x=n /\ truth x r /\ 0 < shown r /\ gaps r <= k.
Definition hidden x r := losses r < fails x.
Definition raised x r := passes x * shown r < wins r * size x.
Definition TrialSize n k m :=
  exists (tag : Batch -> nat) (a b : nat -> Report -> bool),
    (forall x, tag x < m) /\
    forall x r, valid n k x r ->
      (a (tag x) r = true <-> hidden x r) /\ (b (tag x) r = true <-> raised x r).
Definition Joint d n k m :=
  exists (tag : Book -> Batch -> nat) (a b c : nat -> Book -> Report -> bool),
    (forall x z, tag x z < m) /\
    forall x z y r, feasible d x y -> valid n k z r ->
      (a (tag x z) y r = true <-> x=y) /\
      (b (tag x z) y r = true <-> hidden z r) /\
      (c (tag x z) y r = true <-> raised z r).

Definition allType (p : Type -> Prop) := forall A, p A.
Definition allOf (A : Type) (p : A -> Prop) := forall i, p i.
Definition someOf (A : Type) (p : A -> Prop) := exists i, p i.
Definition apart (A : Type) (a b : A) := a <> b.
Definition eachTag (A : Type) (p : (list A -> bool) -> Prop) := forall tag, p tag.

Record History (A : Type) := {
  front : list A; back : list A; lost : option A;
  clean : NoDup (front ++ back);
  unique : forall a, lost = Some a -> ~In a (front ++ back)
}.
Arguments front {A} _.
Arguments back {A} _.
Arguments lost {A} _.
Definition survivors {A} (h : History A) := front h ++ back h.
Definition original {A} (h : History A) :=
  front h ++ match lost h with None => back h | Some a => a::back h end.
Definition gone {A} (h : History A) := match lost h with None => false | Some _ => true end.
Definition observe {A} (tag : list A -> bool) (h : History A) :=
  (survivors h, tag (original h)).
Definition eachHistory A (p : History A -> Prop) := forall h, p h.
Definition detect A (tag : list A -> bool) :=
  exists read, forall h, read (observe tag h) = gone h.
Definition deleted A (h : History A) := gone h = true.
Definition absent A (h : History A) (a : A) := ~In a (survivors h).
Definition possible A (tag : list A -> bool) (h : History A) a :=
  exists g, observe tag g = observe tag h /\ lost g = Some a.
Definition knows A (tag : list A -> bool) (h : History A) (p : History A -> Prop) :=
  (exists g, observe tag g = observe tag h) /\ forall g, observe tag g = observe tag h -> p g.
Definition knowsLoss A tag h := knows A tag h (fun g => gone g = true).
Definition knowsWho A tag h a := knows A tag h (fun g => lost g = Some a).
Definition allP (p : Prop -> Prop) := forall X, p X.

Definition residue x y := (x+5*y) mod 13.
Definition distance x y u v := (x-u)+(u-x)+(y-v)+(v-y).

Definition within n x z y r :=
  feasible 4 x y /\ valid n 4 z r /\ length x - length y + gaps r <= 4.

Definition SharedFour n m :=
  exists tag : Book -> Batch -> nat, (forall x z, tag x z < m) /\
    forall x z x' z' y r, within n x z y r -> within n x' z' y r -> tag x z = tag x' z' ->
      (x=y <-> x'=y) /\ (hidden z r <-> hidden z' r) /\ (raised z r <-> raised z' r).

Definition BookLaw : Prop :=
allN (fun d => allN (fun m =>
  iffP (BookSize d m) (leN (more d) m)))
.

Definition TrialLaw : Prop :=
allN (fun n => allN (fun k => allN (fun m =>
  implies (positive n)
    (iffP (TrialSize n k m) (leN (smaller (more k) n) m)))))
.

Definition PackLaw : Prop :=
allN (fun d => allN (fun n => allN (fun k => allN (fun m =>
  implies (positive n)
    (iffP (Joint d n k m) (leN (mulN (more d) (smaller (more k) n)) m))))))
.

Definition SizeLaw : Prop :=
both (Joint 4 17 4 25) (deny (Joint 4 17 4 24))
.

Definition RateLaw : Prop :=
eachBatch (fun x => eachReport (fun r =>
  implies (truth x r)
    (iffP (eqN (mulN (wins r) (size x)) (mulN (passes x) (shown r)))
      (eqN (mulN (losses r) (gaps r)) (mulN (minus (fails x) (losses r)) (shown r))))))
.

Definition PossibleLaw : Prop :=
allType (fun A => eachTag A (fun tag => eachHistory A (fun h =>
  implies (detect A tag) (implies (deleted A h)
    (allOf A (fun a => iffP (possible A tag h a) (absent A h a)))))))
.

Definition IdentityLaw : Prop :=
allType (fun A => eachTag A (fun tag => eachHistory A (fun h =>
  implies (detect A tag) (implies (deleted A h)
    (iffP (both (knowsLoss A tag h) (deny (someOf A (fun a => knowsWho A tag h a))))
          (someOf A (fun a => someOf A (fun b =>
            both (apart A a b) (both (absent A h a) (absent A h b))))))))))
.

Definition WitnessLaw : Prop :=
iffP IdentityLaw (allP (fun P => implies (deny (deny P)) P))
.

Definition ResidueLaw : Prop :=
allN (fun x => allN (fun y => allN (fun u => allN (fun v =>
  implies (leN (distance x y u v) 4)
    (implies (eqN (residue x y) (residue u v))
      (both (eqN x u) (eqN y v)))))))
.

Definition SharedLaw : Prop :=
allN (fun n => allN (fun m =>
  implies (leN 5 n)
    (iffP (SharedFour n m) (leN 13 m))))
.

(* Reuse the finite injection argument from Room A's FirstOffer. *)
Lemma fit_count (a b : nat) (f : nat -> nat)
    (fits : forall x, x < a -> f x < b)
    (inj : forall x y, x < a -> y < a -> f x = f y -> x = y) : a <= b.
Proof.
  assert (sub : incl (map f (seq 0 a)) (seq 0 b)).
  { intros y hy. apply in_map_iff in hy as [x [<- hx]].
    apply in_seq in hx. apply in_seq. specialize (fits x ltac:(lia)). lia. }
  assert (nodup : forall xs, (forall x, In x xs -> x < a) -> NoDup xs -> NoDup (map f xs)).
  { intros xs ok uniq. induction uniq as [|x xs outside tail ih].
    - constructor.
    - cbn. constructor.
      + intro inside. apply in_map_iff in inside as [y [e seen]].
        assert (xy : y = x) by (apply inj; [apply ok; now right|apply ok; now left|assumption]).
        subst y. contradiction.
      + apply ih. intros y hy. apply ok. now right. }
  assert (bound : forall x, In x (seq 0 a) -> x < a)
    by (intros x hx; apply in_seq in hx; lia).
  pose proof (NoDup_incl_length (nodup _ bound (seq_NoDup a 0)) sub) as h.
  now rewrite length_map, !length_seq in h.
Qed.

(* Read a shortfall from a total modulo a known width. *)
Definition short m small t :=
  if small mod m <=? t then t - (small mod m) else t+m - (small mod m).

Lemma exact_short m small large :
  small <= large -> large < small + m ->
  short m small (large mod m) = large - small.
Proof.
  intros low high. assert (pos : m <> 0) by lia.
  pose proof (Nat.mod_upper_bound small m pos) as rest.
  pose proof (Nat.div_mod small m pos) as eq.
  unfold short.
  destruct (Nat.lt_ge_cases (small mod m + (large-small)) m) as [lt|ge].
  - assert (a : small mod m + (large-small) = large mod m).
    { apply (Nat.mod_unique large m (small/m)); lia. }
    rewrite <- a. destruct (Nat.leb_spec0 (small mod m) (small mod m + (large-small))); lia.
  - assert (a : small mod m + (large-small) - m = large mod m).
    { apply (Nat.mod_unique large m (S (small/m))); [lia|]. rewrite Nat.mul_succ_r. lia. }
    rewrite <- a. destruct (Nat.leb_spec0 (small mod m) (small mod m + (large-small) - m)); lia.
Qed.

Lemma kept_bounds x y : kept x y ->
    length y <= length x /\ (length x = length y -> x=y).
Proof.
  intro h. induction h as [|i x y sub [le eq]|i x y sub [le eq]]; cbn.
  - auto.
  - split; [lia|intros; exfalso; lia].
  - split; [lia|]. intro same. f_equal. apply eq. lia.
Qed.

Lemma keep_all (x : Book) : kept x x.
Proof. induction x; [apply empty|now apply retain]. Qed.

Lemma keep_suffix (x y : Book) : kept (x++y) y.
Proof. induction x; cbn; [apply keep_all|now apply lose]. Qed.

(* Reversed consecutive IDs give nested suffixes. *)
Definition ledger i := rev (seq 0 i).

Lemma ledger_length i : length (ledger i) = i.
Proof. unfold ledger. rewrite length_rev, length_seq. reflexivity. Qed.

Lemma keep_ledger d i j : i <= j -> j <= d -> feasible d (ledger j) (ledger i).
Proof.
  intros a b. split.
  - unfold ledger. apply NoDup_rev, seq_NoDup.
  - split.
    + unfold ledger. replace j with (i+(j-i)) by lia.
      rewrite seq_app, rev_app_distr. apply keep_suffix.
    + rewrite !ledger_length. lia.
Qed.

Lemma ledger_pair d i j : i < S d -> j < S d ->
  exists y, feasible d (ledger i) y /\ feasible d (ledger j) y /\
    ((ledger i=y <-> ledger j=y) -> i=j).
Proof.
  intros hi hj. destruct (Nat.le_ge_cases i j).
  - exists (ledger i). split; [apply keep_ledger; lia|].
    split; [apply keep_ledger; lia|]. intro pair.
    pose proof (proj1 pair eq_refl) as same.
    apply (f_equal (@length nat)) in same. rewrite !ledger_length in same. lia.
  - exists (ledger j). split; [apply keep_ledger; lia|].
    split; [apply keep_ledger; lia|]. intro pair.
    pose proof (proj2 pair eq_refl) as same.
    apply (f_equal (@length nat)) in same. rewrite !ledger_length in same. lia.
Qed.

Theorem book_law : BookLaw.
Proof.
  intros d m. split.
  - intros [mark [read [fit ok]]]. apply (fit_count (S d) m (fun i => mark (ledger i))).
    + intros i _. apply fit.
    + intros i j hi hj e.
      destruct (ledger_pair d i j hi hj) as [y [a [b split]]].
      apply split. rewrite <- (ok _ _ a), <- (ok _ _ b), e. reflexivity.
  - intro enough. unfold leN, more in enough.
    exists (fun x => length x mod m),
           (fun y t => short m (length y) t =? 0).
    split; [intro x; apply Nat.mod_upper_bound; lia|].
    intros x y [_ [sub bound]]. destruct (kept_bounds x y sub) as [le eq].
    rewrite Nat.eqb_eq, exact_short by lia.
    split; [intro z; apply eq; lia | intros ->; lia].
Qed.

Lemma totals x r : truth x r ->
  shown r + gaps r = size x /\ losses r <= fails x /\ fails x <= losses r + gaps r /\
  passes x + fails x = size x.
Proof.
  unfold shown, wins, losses, gaps, size, passes, fails.
  intro h. induction h as [|b x r h ih|b x r h ih]; [cbn;lia| |];
    destruct b; cbn in *; lia.
Qed.

Theorem rate_law : RateLaw.
Proof.
  intros x r good. unfold iffP, eqN, mulN, minus.
  destruct (totals x r good) as [total [le [_ count]]].
  assert (sum : shown r = wins r + losses r) by reflexivity.
  nia.
Qed.

Lemma rate_exact n k x r : valid n k x r ->
  (losses r * n < fails x * shown r <-> raised x r).
Proof.
  intros [len [good _]]. unfold raised.
  destruct (totals x r good) as [total [le [_ count]]].
  assert (sum : shown r = wins r + losses r) by reflexivity.
  nia.
Qed.

Definition width n k := Nat.min (S k) n.
Definition stair n i := repeat false i ++ repeat true (n-i).
Definition shared n i j :=
  repeat (Some false) i ++ repeat None (j-i) ++ repeat (Some true) (n-j).

Lemma append_truth x y r s :
    truth x r -> truth y s -> truth (x++y) (r++s).
Proof.
  intros t u. induction t; cbn; [assumption|now apply reveal|now apply hide].
Qed.

Lemma same_run b n :
  truth (repeat b n) (repeat (Some b) n) /\ truth (repeat b n) (repeat None n).
Proof.
  induction n as [|n [a b']]; cbn.
  - split; apply finish.
  - split; [now apply reveal|now apply hide].
Qed.

Lemma matching n i j : i <= j -> j <= n ->
    truth (stair n i) (shared n i j) /\ truth (stair n j) (shared n i j).
Proof.
  intros i_le j_le. unfold stair, shared.
  pose proof (proj1 (same_run false i)) as first.
  pose proof (proj1 (same_run true (n-j))) as last.
  pose proof (append_truth _ _ _ _ first (append_truth _ _ _ _ (proj2 (same_run true (j-i))) last)) as a.
  pose proof (append_truth _ _ _ _ first (append_truth _ _ _ _ (proj2 (same_run false (j-i))) last)) as b.
  rewrite <- repeat_app in a.
  replace (j-i+(n-j)) with (n-i) in a by lia.
  rewrite app_assoc, <- repeat_app in b.
  replace (i+(j-i)) with j in b at 1 by lia. now split.
Qed.

Lemma copies {X : Type} (eq : forall a b : X, {a=b}+{a<>b}) u v n :
    count_occ eq (repeat u n) v = if eq u v then n else 0.
Proof. induction n; cbn; destruct (eq u v); congruence. Qed.

Lemma fields n i j :
   losses (shared n i j) = i /\ wins (shared n i j) = n-j /\
   gaps (shared n i j) = j-i.
Proof.
  unfold losses, wins, gaps, shared. rewrite !count_occ_app, !copies. cbn. lia.
Qed.

Lemma length_fails n i : i <= n -> size (stair n i) = n /\ fails (stair n i) = i.
Proof.
  intro ok. unfold size, fails, stair.
  rewrite length_app, !repeat_length, count_occ_app, !copies. cbn. lia.
Qed.

Lemma ascending n k i j : i <= j -> j < width n k ->
  valid n k (stair n i) (shared n i j) /\ valid n k (stair n j) (shared n i j) /\
  ((hidden (stair n i) (shared n i j) <-> hidden (stair n j) (shared n i j)) -> i=j).
Proof.
  intros le lim. unfold width in lim.
  destruct (matching n i j le ltac:(lia)) as [a b].
  destruct (fields n i j) as [u [v w]].
  destruct (length_fails n i ltac:(lia)) as [ai bi].
  destruct (length_fails n j ltac:(lia)) as [aj bj].
  unfold valid, hidden, shown. rewrite ai,aj,bi,bj,u,v,w.
  repeat split; (assumption || lia).
Qed.

Lemma trial_pair n k i j : i < width n k -> j < width n k ->
  exists r, valid n k (stair n i) r /\ valid n k (stair n j) r /\
    ((hidden (stair n i) r <-> hidden (stair n j) r) -> i=j).
Proof.
  intros hi hj. destruct (Nat.le_ge_cases i j) as [le|ge].
  - exists (shared n i j). exact (ascending n k i j le hj).
  - exists (shared n j i). destruct (ascending n k j i ge hi) as [a [b f]].
    split; [exact b|]. split; [exact a|]. intro eq. symmetry. now apply f; symmetry.
Qed.

Definition restored m t r := losses r + short m (losses r) t.
Lemma trial_exact n k m x r : width n k <= m -> valid n k x r ->
    restored m (fails x mod m) r = fails x.
Proof.
  intros room [sz [good [display limit]]].
  destruct (totals x r good) as [a [b [c _]]]. unfold width in room.
  unfold restored. rewrite exact_short by lia. lia.
Qed.

Theorem trial_law : TrialLaw.
Proof.
  intros n k m pn. unfold positive in pn. change (TrialSize n k m <-> width n k <= m).
  split.
  - intros [tag [a [b [fit ok]]]].
    apply (fit_count _ _ (fun i => tag (stair n i))).
    + intros i _. apply fit.
    + intros i j hi hj e. destruct (trial_pair n k i j hi hj) as [r [x [y sep]]].
      apply sep. rewrite <- (proj1 (ok _ _ x)), <- (proj1 (ok _ _ y)), e. reflexivity.
  - intro bound.
    exists (fun x => fails x mod m), (fun t r => losses r <? restored m t r),
      (fun t r => losses r * n <? restored m t r * shown r).
    split.
    + intro x. apply Nat.mod_upper_bound. unfold width in bound. lia.
    + intros x r v. rewrite (trial_exact _ _ _ _ _ bound v), !Nat.ltb_lt.
      split; [reflexivity|exact (rate_exact _ _ _ _ v)].
Qed.

Lemma joint_lower d n k m : 0 < n -> Joint d n k m -> S d * width n k <= m.
Proof.
  intros pn [tag [a [b [c [fit ok]]]]].
  set (v:=width n k).
  assert (pos : v<>0) by (unfold v,width; lia).
  assert (slice : forall e, e < S d * v -> e/v < S d).
  { intros e small. pose proof (Nat.div_mod e v pos). nia. }
  apply (fit_count _ _ (fun e => tag (ledger (e/v)) (stair n (e mod v)))).
  - intros e _. apply fit.
  - intros i j hi hj same.
    destruct (ledger_pair d _ _ (slice i hi) (slice j hj)) as [y [p [q ab]]].
    destruct (trial_pair n k _ _ (Nat.mod_upper_bound i v pos) (Nat.mod_upper_bound j v pos))
      as [r [f [g cd]]].
    destruct (ok _ _ _ _ p f) as [u [w _]].
    destruct (ok _ _ _ _ q g) as [u' [w' _]].
    assert (a1 : i/v=j/v) by (apply ab; rewrite <-u, <-u', same; reflexivity).
    assert (a2 : i mod v=j mod v) by (apply cd; rewrite <-w, <-w', same; reflexivity).
    pose proof (Nat.div_mod i v pos) as s. rewrite a1,a2 in s.
    exact (eq_trans s (eq_sym (Nat.div_mod j v pos))).
Qed.

Lemma joint_upper d n k m : 0 < n -> S d * width n k <= m -> Joint d n k m.
Proof.
  intros pn room.
  set (v:=width n k) in *.
  destruct (proj2 (book_law d (S d)) (Nat.le_refl _)) as [book [read [fit1 correct1]]].
  destruct (proj2 (trial_law n k v pn) (Nat.le_refl v)) as [trial [h [up [fit2 correct2]]]].
  exists (fun x z => v * book x + trial z),
         (fun t y _ => read y (t/v)),
         (fun t _ r => h (t mod v) r),
         (fun t _ r => up (t mod v) r).
  split.
  - intros x z. specialize (fit1 x). specialize (fit2 z). nia.
  - intros x z y r p q.
    assert (first : book x=(v*book x+trial z)/v).
    { apply (Nat.div_unique _ _ _ (trial z)); [apply fit2|reflexivity]. }
    assert (second : trial z=(v*book x+trial z) mod v).
    { apply (Nat.mod_unique _ _ (book x)); [apply fit2|reflexivity]. }
    rewrite <-first, <-second. exact (conj (correct1 _ _ p) (correct2 _ _ q)).
Qed.

Theorem pack_law : PackLaw.
Proof.
  intros d n k m pos. split.
  - apply joint_lower. exact pos.
  - apply joint_upper. exact pos.
Qed.

Theorem size_law : SizeLaw.
Proof.
  split.
  - apply (proj2 (pack_law _ _ _ _ (Nat.lt_0_succ 16))). vm_compute. lia.
  - intro h. apply (proj1 (pack_law _ _ _ _ (Nat.lt_0_succ 16))) in h. vm_compute in h. lia.
Qed.

Definition keepAll A (h : History A) : History A.
Proof.
  refine {| front := []; back := survivors h; lost := None;
            clean := clean A h |}.
  intros a e. discriminate e.
Defined.

Definition addBack A (h : History A) a (free : absent A h a) : History A.
Proof.
  refine {| front := []; back := survivors h; lost := Some a;
            clean := clean A h |}.
  intros b same. inversion same; subst. exact free.
Defined.

Lemma changed A tag (h : History A) : detect A tag -> deleted A h ->
  tag (original h) = negb (tag (survivors h)).
Proof.
  intros [read ok] yes.
  assert (diff : tag (original h) <> tag (survivors h)).
  { intro s. pose proof (ok h) as a. pose proof (ok (keepAll A h)) as b.
    unfold deleted in yes.
    change (read (survivors h,tag (survivors h))=false) in b.
    unfold observe in a. rewrite s,b,yes in a. discriminate a. }
  destruct (tag (original h)), (tag (survivors h)); cbn; congruence.
Qed.

Theorem possible_law : PossibleLaw.
Proof.
  intros A tag h detects yes a. split.
  - intros [g [same gone']].
    unfold absent. pose proof (f_equal fst same) as eq.
    change (survivors g = survivors h) in eq.
    rewrite <-eq. exact (unique A g a gone').
  - intro missing. set (g := addBack A h a missing).
    exists g. split; [|reflexivity]. unfold observe.
    rewrite (changed A tag h detects yes), (changed A tag g detects eq_refl).
    reflexivity.
Qed.

Lemma certainly A tag h : detect A tag -> deleted A h -> knowsLoss A tag h.
Proof.
  intros [read ok] yes. split.
  - exists h. reflexivity.
  - intros g same. rewrite <- (ok g),same,ok. exact yes.
Qed.

Lemma distinguish A tag h :
   detect A tag -> deleted A h ->
   (exists a b, a<>b /\ absent A h a /\ absent A h b) ->
   ~ (exists x, knowsWho A tag h x).
Proof.
  intros detects yes [a [b [diff [ha hb]]]] [x [_ unique_id]].
  destruct (proj2 (possible_law A tag h detects yes a) ha) as [p [p1 p2]].
  destruct (proj2 (possible_law A tag h detects yes b) hb) as [q [q1 q2]].
  pose proof (unique_id p p1). pose proof (unique_id q q1). congruence.
Qed.

Theorem identity_law : IdentityLaw.
Proof.
  intros A tag h detects yes. split.
  - intros [sure noid].
    apply NNPP. intro single. apply noid.
    assert (found : exists a, lost h = Some a).
    { unfold deleted, gone in yes. destruct (lost h) as [a|].
      - now exists a.
      - discriminate yes. }
    destruct found as [a e].
    exists a. split; [now exists h|].
    intros g s. pose proof (proj2 sure g s) as did.
    unfold gone in did. destruct (lost g) as [b|] eqn:eb; [|discriminate did].
    destruct (classic (a=b)) as [eq|neq]; [now subst|].
    exfalso. apply single. exists a,b. split; [exact neq|].
    split.
    + exact (unique A h a e).
    + apply (proj1 (possible_law A tag h detects yes b)). now exists g.
  - intro rivals. split; [exact (certainly _ _ _ detects yes)|].
    exact (distinguish _ _ _ detects yes rivals).
Qed.

Definition parity A (l : list A) := Nat.odd (length l).

Lemma parity_detects A : detect A (parity A).
Proof.
  exists (fun pair => xorb (parity A (fst pair)) (snd pair)).
  intros [front0 back0 [x|] clean0 fresh0];
    unfold observe, parity, original, survivors, gone; cbn.
  - rewrite !length_app. cbn. rewrite Nat.add_succ_r, Nat.odd_succ, <- Nat.negb_odd.
    destruct (Nat.odd (length front0 + length back0)); reflexivity.
  - apply xorb_nilpotent.
Qed.

Inductive Token (P : Prop) : Type :=
| fixed : Token P
| extra : P -> Token P.
Definition sample P : History (Token P).
Proof.
  refine {| front:=[]; back:=[]; lost:=Some (fixed P) |}.
  - apply NoDup_nil.
  - intros a _ z. contradiction.
Defined.

Lemma extract P : (~~P) -> IdentityLaw -> P.
Proof.
  intros nn law. set (h:=sample P).
  pose proof (parity_detects (Token P)) as ok.
  assert (yes : deleted (Token P) h) by reflexivity.
  assert (unknown : ~exists a, knowsWho _ (parity _) h a).
  { intros [a [_ only]]. apply nn. intro p.
    pose proof (only h eq_refl) as base.
    change (Some (fixed P) = Some a) in base.
    assert (abs : absent _ h (extra P p)) by (unfold absent; cbn; tauto).
    destruct (proj2 (possible_law _ _ _ ok yes _ ) abs) as [g [eq e]].
    pose proof (only g eq). congruence. }
  destruct (proj1 (law _ _ _ ok yes) (conj (certainly _ _ _ ok yes) unknown))
    as [u [v [ne _]]].
  destruct u as [|p],v as [|q]; [contradiction|exact q|exact p|exact p].
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  split.
  - intros law P nn. exact (extract P nn law).
  - intros dn A tag h ok yes. split.
    + intros [kn noid]. apply dn. intro single. apply noid.
      assert (found : exists a, lost h = Some a).
      { unfold deleted, gone in yes. destruct (lost h) as [a|].
        - now exists a.
        - discriminate yes. }
      destruct found as [a e].
      exists a. split; [now exists h|].
      intros g s. pose proof (proj2 kn g s) as did.
      unfold gone in did. destruct (lost g) as [b|] eqn:eb; [|discriminate did].
      f_equal. apply dn. intro diff. apply single. exists b,a. split; [exact diff|].
      split.
      * apply (proj1 (possible_law _ _ _ ok yes b)). now exists g.
      * exact (unique A h a e).
    + intro rivals. split; [exact (certainly _ _ _ ok yes)|].
      exact (distinguish _ _ _ ok yes rivals).
Qed.

Theorem residue_law : ResidueLaw.
Proof.
  intros x y u v bound same. unfold leN,distance in bound. unfold eqN,residue in same.
  unfold both,eqN.
  pose proof (Nat.div_mod (x+5*y) 13 ltac:(lia)) as a.
  pose proof (Nat.div_mod (u+5*v) 13 ltac:(lia)) as b.
  assert (near : (x+5*y)/13=(u+5*v)/13 \/ (x+5*y)/13=(u+5*v)/13+1 \/
         (u+5*v)/13=(x+5*y)/13+1) by lia.
  destruct near as [one|[two|three]]; lia.
Qed.

Lemma sufficient_four n m : 13<=m -> SharedFour n m.
Proof.
  intro cap. exists (fun x z => residue (length x) (fails z)). split.
  - intros x z. unfold residue. apply Nat.lt_le_trans with 13.
    + apply Nat.mod_upper_bound; lia.
    + assumption.
  - intros x z u v y r [[_ [ax _]] [bz c]] [[_ [eu _]] [fv g]] same.
    destruct (kept_bounds x y ax) as [xlow xeq].
    destruct (kept_bounds u y eu) as [ulow ueq].
    destruct (totals _ _ (proj1 (proj2 bz))) as [az [lz [hz sz]]].
    destruct (totals _ _ (proj1 (proj2 fv))) as [av [lv [hv sv]]].
    assert (lim : distance (length x) (fails z) (length u) (fails v) <= 4)
      by (unfold distance; lia).
    destruct (residue_law _ _ _ _ lim same) as [len num].
    unfold eqN in len,num. split.
    + split; intro e; [apply ueq|apply xeq]; subst; lia.
    + rewrite <- (rate_exact _ _ _ _ bz), <- (rate_exact _ _ _ _ fv).
      unfold hidden. rewrite num. tauto.
Qed.

Definition cell (i : nat) := nth i [(3,2);(4,2);(2,0);(1,3);(2,3);(3,3);(1,1);(2,1);(3,1);(2,4);(0,2);(1,2);(2,2)] (0,0).

Lemma cells i : i<13 ->
  distance (fst (cell i)) (snd (cell i)) 2 2 <= 2 /\
  residue (fst (cell i)) (snd (cell i)) = i.
Proof.
  intro small.
  do 13 (destruct i as [|i]; [vm_compute; split; [lia|reflexivity]|]).
  lia.
Qed.

Lemma shared_separate n (hn : 5<=n) (tag : Book -> Batch -> nat)
    (sep : forall x z x' z' y r, within n x z y r -> within n x' z' y r ->
       tag x z = tag x' z' ->
       (x=y <-> x'=y) /\ (hidden z r <-> hidden z' r) /\ (raised z r <-> raised z' r))
    x i y j :
    distance x i 2 2 <= 2 -> distance y j 2 2 <= 2 -> i<=j ->
    tag (ledger x) (stair n i) = tag (ledger y) (stair n j) -> x=y /\ i=j.
Proof.
  intros a b ord same. unfold distance in a,b.
  assert (cap : j<width n 4) by (unfold width; lia).
  destruct (ascending n 4 i j ord cap) as [p [q distinct]].
  destruct (fields n i j) as [_ [_ g]].
  set (u:= Nat.min x y).
  assert (left : within n (ledger x) (stair n i) (ledger u) (shared n i j)).
  { unfold within,u. split; [apply keep_ledger; lia|].
    split; [assumption|rewrite !ledger_length;lia]. }
  assert (right : within n (ledger y) (stair n j) (ledger u) (shared n i j)).
  { unfold within,u. split; [apply keep_ledger; lia|].
    split; [assumption|rewrite !ledger_length;lia]. }
  destruct (sep _ _ _ _ _ _ left right same) as [book [trial _]].
  split; [|exact (distinct trial)].
  unfold u in book. destruct (Nat.le_ge_cases x y) as [le|ge].
  - rewrite Nat.min_l in book by lia. specialize (proj1 book eq_refl) as eq.
    apply (f_equal (@length nat)) in eq. rewrite !ledger_length in eq. lia.
  - rewrite Nat.min_r in book by lia. specialize (proj2 book eq_refl) as eq.
    apply (f_equal (@length nat)) in eq. rewrite !ledger_length in eq. lia.
Qed.

Lemma lower_four n m : 5<=n -> SharedFour n m -> 13<=m.
Proof.
  intros hn [tag [fit sep]].
  apply (fit_count _ _ (fun i => tag (ledger (fst (cell i))) (stair n (snd (cell i))))).
  - intros i _. apply fit.
  - intros i j hi hj same.
    destruct (cells i hi) as [a u]. destruct (cells j hj) as [b v].
    destruct (Nat.le_ge_cases (snd (cell i)) (snd (cell j))) as [le|ge].
    + destruct (shared_separate n hn tag sep _ _ _ _ a b le same) as [one two].
      now rewrite <-u at 1; rewrite one,two.
    + destruct (shared_separate n hn tag sep _ _ _ _ b a ge (eq_sym same)) as [one two].
      now rewrite <-v at 1; rewrite one,two.
Qed.

Theorem shared_law : SharedLaw.
Proof.
  intros n m bound. split; [exact (lower_four _ _ bound)|apply sufficient_four].
Qed.
