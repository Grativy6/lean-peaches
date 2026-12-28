From Stdlib Require Import Arith Lia Bool.

Definition Num := nat.
Definition Mask := Num -> bool.
Definition zero := 0.
Definition one := 1.
Definition two := 2.
Definition four := 4.
Definition plus (x y : Num) := x + y.
Definition nextN (x : Num) := S x.
Definition parity (x : Num) := x mod 2.
Definition flipN (x : Num) := 1 - x.
Definition passed (i j : Num) := if Nat.leb i j then 0 else 1.
Definition pickN (i j a b : Num) := if Nat.eqb i j then a else b.
Definition below (x y : Num) := x < y.
Definition atMost (x y : Num) := x <= y.
Definition equalN (x y : Num) := x = y.
Definition different (x y : Num) := x <> y.
Definition leBit (x y : Num) := Nat.leb x y.
Definition andBit (x y : bool) := andb x y.
Definition onBit (x : bool) := x = true.
Definition both (p q : Prop) := p /\ q.
Definition either (p q : Prop) := p \/ q.
Definition iffP (p q : Prop) := p <-> q.
Definition implies (p q : Prop) := p -> q.
Definition allN (f : Num -> Prop) := forall i, f i.
Definition someN (f : Num -> Prop) := exists i, f i.
Definition allMask (f : Mask -> Prop) := forall p, f p.
Definition someMask (f : Mask -> Prop) := exists p, f p.
Definition times (x y : Num) := x*y.
Definition allWeight (f : (Num -> Num) -> Prop) := forall w, f w.
Definition allWorld (f : (Num -> Mask) -> Prop) := forall w, f w.

Fixpoint accumulate (m : nat) (w : nat -> nat) : nat :=
  match m with 0 => 0 | S k => accumulate k w + w k end.

Definition Sale : Num -> Num -> Num -> Num :=
fun s j i => parity (plus (plus (plus s j) i) (passed i j))
.

Definition Accept : Num -> Mask -> Num -> Prop :=
fun m p j => both (below j m) (onBit (p j))
.

Definition Join : Mask -> Mask -> Mask :=
fun p q j => andBit (p j) (q j)
.

Definition One : Num -> Mask -> Prop :=
fun m p =>
  someN (fun j => both (Accept m p j)
    (allN (fun k => implies (Accept m p k) (equalN k j))))
.

Definition Known : Num -> Num -> Mask -> Prop :=
fun m s p =>
  someN (fun j => both (Accept m p j)
    (allN (fun k => implies (Accept m p k)
      (allN (fun i => implies (atMost i m) (equalN (Sale s j i) (Sale s k i)))))))
.

Definition Unseen : Num -> Num -> Mask -> Prop :=
fun m s p =>
  allN (fun i => implies (atMost i m)
    (someN (fun j => someN (fun k =>
      both (Accept m p j) (both (Accept m p k)
        (different (Sale s j i) (Sale s k i)))))))
.

Definition Zigzag : Num -> Mask -> Prop :=
fun m p =>
  someN (fun a => someN (fun b => someN (fun c =>
    both (Accept m p a) (both (Accept m p b) (both (Accept m p c)
      (both (below a b) (both (below b c)
        (both (different (parity a) (parity b))
          (different (parity b) (parity c))))))))))
.

Definition Window : Num -> Mask :=
fun a j => andBit (leBit a j) (leBit j (plus a two))
.

Definition EdgeLaw : Prop :=
allN (fun s => implies (below s two)
  (allN (fun j => allN (fun i =>
    equalN (plus (Sale s j i) (Sale s j (nextN i)))
      (pickN i j (plus s s) one)))))
.

Definition KnownLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allMask (fun p => iffP (Known m s p) (One m p)))))
.

Definition UnseenLaw : Prop :=
allN (fun m => allN (fun s =>
  allMask (fun p => iffP (Unseen m s p) (Zigzag m p))))
.

Definition PairLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allMask (fun p => allMask (fun q =>
    both (iffP (Known m s (Join p q)) (One m (Join p q)))
      (iffP (Unseen m s (Join p q)) (Zigzag m (Join p q))))))))
.

Definition DistanceLaw : Prop :=
allN (fun s => allN (fun a => allN (fun b => implies (below a b)
  (allN (fun i => iffP (equalN (Sale s a i) (Sale s b i))
    (iffP (both (below a i) (atMost i b))
      (different (parity a) (parity b))))))))
.

Definition WitnessLaw : Prop :=
allN (fun m => implies (below four m)
  (allN (fun s => implies (below s two)
    (both (Unseen m s (Window zero))
      (both (Unseen m s (Window two))
        (Known m s (Join (Window zero) (Window two))))))))
.

Definition After : Num -> Num -> Num :=
fun m j => pickN (nextN j) m zero (nextN j)
.

Definition Shows : Num -> Num -> Num -> Num -> Prop :=
fun m j t i =>
  either (equalN i j) (both (equalN t one) (equalN i (After m j)))
.

Definition Same : Num -> Num -> Num -> Num -> Num -> Prop :=
fun m j t k u =>
  allN (fun i => iffP (Shows m j t i) (Shows m k u i))
.

Definition First : Num -> Num -> Num :=
fun _s r => r
.

Definition Second : Num -> Num -> Num :=
fun s r => parity (plus s r)
.

Definition ComplementLaw : Prop :=
allN (fun s => implies (below s two)
  (allN (fun j => allN (fun i =>
    equalN (plus (Sale s j i) (Sale (flipN s) j i)) one))))
.

Definition AloneLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allN (fun j => allN (fun r => implies (below r two)
    (both (Same m j (First s r) j (First (flipN s) r))
      (Same m j (Second s r) j (Second (flipN s) (flipN r)))))))))
.

Definition ReadMaskLaw : Prop :=
allN (fun m => implies (below two m)
  (allN (fun j => implies (below j m)
    (allN (fun k => implies (below k m)
      (allN (fun r => implies (below r two)
        (allN (fun t => implies (below t two)
          (iffP (Same m j r k t)
            (both (equalN j k) (equalN r t))))))))))))
.

Definition TogetherLaw : Prop :=
allN (fun m => implies (below two m)
  (allN (fun j => implies (below j m)
    (allN (fun k => implies (below k m)
      (allN (fun s => implies (below s two)
        (allN (fun t => implies (below t two)
          (allN (fun r => implies (below r two)
            (allN (fun u => implies (below u two)
              (implies (Same m j (First s r) k (First t u))
                (implies (Same m j (Second s r) k (Second t u))
                  (both (equalN j k) (equalN s t)))))))))))))))))
.

Definition FairLaw : Prop :=
allN (fun s => implies (below s two)
  (both (equalN (plus (First s zero) (First s one)) one)
        (equalN (plus (Second s zero) (Second s one)) one)))
.

Definition LimitLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (iffP (someMask (fun p => someMask (fun q =>
    both (Unseen m s p) (both (Unseen m s q) (Known m s (Join p q))))))
    (below four m))))
.

Definition Total : Num -> (Num -> Num) -> Num :=
fun m w => accumulate m w
.

Definition Count : Num -> Num -> (Num -> Num) -> Num -> Num :=
fun m s w i => accumulate m (fun j => times (w j) (Sale s j i))
.

Definition Prior : Num -> (Num -> Num) -> Prop :=
fun m w => allN (fun j => implies (below j m) (below zero (w j)))
.

Definition Covered : Num -> (Num -> Num) -> Mask -> Prop :=
fun m v p => allN (fun j => implies (below j m)
  (implies (below zero (v j)) (onBit (p j))))
.

Definition EqualOdds : Num -> Num -> (Num -> Num) -> (Num -> Num) -> Prop :=
fun m s w v => both (equalN (Total m w) (Total m v))
  (allN (fun i => implies (atMost i m)
    (equalN (Count m s w i) (Count m s v i))))
.

Definition OddsLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allWeight (fun w => allWeight (fun v => allMask (fun p =>
    implies (Prior m w) (implies (Covered m v p)
      (implies (EqualOdds m s w v)
        (allN (fun j => implies (below j m) (onBit (p j))))))))))))
.

Definition Eligible : Num -> (Num -> Mask) -> Num -> Num -> Prop :=
fun m w j s => both (below s two) (Accept m (w s) j)
.

Definition SomeCard : Num -> (Num -> Mask) -> Prop :=
fun m w => someN (fun j => someN (fun s => Eligible m w j s))
.

Definition UniqueCard : Num -> (Num -> Mask) -> Prop :=
fun m w => both (SomeCard m w)
  (allN (fun j => allN (fun s => allN (fun k => allN (fun t =>
    implies (Eligible m w j s) (implies (Eligible m w k t)
      (both (equalN j k) (equalN s t))))))))
.

Definition WholeLedger : Num -> (Num -> Mask) -> Prop :=
fun m w => both (SomeCard m w)
  (allN (fun j => allN (fun s => allN (fun k => allN (fun t =>
    implies (Eligible m w j s) (implies (Eligible m w k t)
      (allN (fun i => implies (atMost i m)
        (equalN (Sale s j i) (Sale t k i))))))))))
.

Definition JointLaw : Prop :=
allN (fun m => allWorld (fun w =>
  iffP (WholeLedger m w) (UniqueCard m w)))
.

Definition NoBellLaw : Prop :=
allN (fun m => allMask (fun p =>
  implies (someN (fun j => Accept m p j))
    (allN (fun i => someN (fun j =>
      both (Accept m p j) (different (Sale zero j i) (Sale one j i)))))))
.

(* Facts about parity are obtained by integer division with remainder. *)
Ltac half x :=
  let h := fresh "division" in let r := fresh "range" in
  pose proof (Nat.div_mod x 2 ltac:(lia)) as h;
  pose proof (Nat.mod_upper_bound x 2 ltac:(lia)) as r.

Lemma bit_range (s j i : nat) : Sale s j i < 2.
Proof. unfold Sale, parity. apply Nat.mod_upper_bound. lia. Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros s hs j i. unfold below, two in hs.
  unfold equalN, Sale, nextN, pickN, one, parity, plus, passed.
  unfold Num in *.
  half (s+j+i+(if i <=? j then 0 else 1)).
  half (s+j+S i+(if S i <=? j then 0 else 1)).
  destruct (Nat.leb_spec0 i j), (Nat.leb_spec0 (S i) j), (Nat.eqb_spec i j); lia.
Qed.

Theorem known_law : KnownLaw.
Proof.
  intros m s hs p. split.
  - intros [j [hj h]]. exists j. split; [exact hj|].
    intros k hk. destruct hj as [bound _].
    unfold below in bound.
    pose proof (h k hk j (Nat.lt_le_incl _ _ bound)) as a.
    pose proof (h k hk (S j) bound) as b.
    pose proof (edge_law s hs j j) as own.
    pose proof (edge_law s hs k j) as other.
    unfold equalN, plus, pickN, nextN, one in *.
    unfold below, two in hs. unfold Num in *.
    rewrite Nat.eqb_refl in own. destruct (Nat.eqb_spec j k); lia.
  - intros [j [hj only]]. exists j. split; [exact hj|].
    intros k hk i _. rewrite (only k hk). reflexivity.
Qed.

Theorem distance_law : DistanceLaw.
Proof.
  intros s a b lt i.
  unfold below in lt.
  unfold iffP, both, Sale, passed, parity, plus, equalN, below, atMost, different.
  unfold Num in *.
  half a. half b.
  half (s+a+i+(if i <=? a then 0 else 1)).
  half (s+b+i+(if i <=? b then 0 else 1)).
  destruct (Nat.leb_spec0 i a), (Nat.leb_spec0 i b); lia.
Qed.

(* Search only below an existing witness. No excluded middle on predicates. *)
Lemma least_point (p : nat -> Prop) (dec : forall i, {p i}+{~p i})
    (ex : exists j, p j) : exists a, p a /\ forall k, p k -> a <= k.
Proof.
  assert (scan : forall n, (exists a, p a /\ forall k, p k -> a <= k)
                  \/ (forall k, k < n -> ~p k)).
  { induction n as [|n ih].
    - right. intros k lt. lia.
    - destruct ih as [found|none]; [now left|].
      destruct (dec n) as [yes|no].
      + left. exists n. split; [exact yes|].
        intros k pk. destruct (Nat.lt_ge_cases k n) as [lt|ge].
        * exfalso. exact (none k lt pk).
        * exact ge.
      + right. intros k lt pk. destruct (Nat.eq_dec k n) as [e|e].
        * subst k. contradiction.
        * exact (none k ltac:(lia) pk). }
  destruct ex as [j pj]. destruct (scan (S j)) as [ok|no].
  - exact ok.
  - exfalso. exact (no j ltac:(lia) pj).
Qed.

Lemma member_dec (m : nat) (p : Mask) (i : nat) :
    {Accept m p i}+{~Accept m p i}.
Proof.
  unfold Accept, both, below, onBit.
  destruct (Compare_dec.lt_dec i m), (p i); intuition discriminate.
Qed.

Lemma alternative (m s i a : nat) (p : Mask) (open : Unseen m s p) (hi : i <= m) :
    exists k, Accept m p k /\ Sale s a i <> Sale s k i.
Proof.
  destruct (open i hi) as [j [k [hj [hk ne]]]].
  destruct (Nat.eq_dec (Sale s a i) (Sale s j i)) as [e|e].
  - exists k. split; [exact hk|]. rewrite e. exact ne.
  - exists j. now split.
Qed.

Theorem unseen_law : UnseenLaw.
Proof.
  intros m s p. unfold Num in *.
  split.
  - intro open.
    destruct (alternative m s 0 0 p open (Nat.le_0_l m)) as [u [hu _]].
    destruct (least_point (Accept m p) (member_dec m p) (ex_intro _ u hu))
      as [a [ha low]].
    assert (test : forall i, {Accept m p i /\ Sale s a 0 <> Sale s i 0}+
                            {~(Accept m p i /\ Sale s a 0 <> Sale s i 0)}).
    { intro i. destruct (member_dec m p i), (Nat.eq_dec (Sale s a 0) (Sale s i 0)); tauto. }
    destruct (least_point _ test (alternative m s 0 a p open (Nat.le_0_l m)))
      as [b [[hb ne] first]].
    assert (ab : a < b).
    { pose proof (low b hb). destruct (Nat.eq_dec a b) as [e|e]; [subst b; contradiction|lia]. }
    pose proof (distance_law s a b ab 0) as d.
    unfold iffP, both, below, atMost, equalN, different in d.
    assert (flip : parity a <> parity b) by (intro e; apply ne; apply d; lia).
    assert (bm : b <= m) by (apply Nat.lt_le_incl; exact (proj1 hb)).
    destruct (alternative m s b b p open bm) as [c [hc diff]].
    assert (bc : b < c).
    { destruct (Nat.lt_ge_cases b c) as [lt|ge]; [exact lt|].
      destruct (Nat.eq_dec b c) as [e|e]; [subst c; contradiction|].
      assert (cb : c < b) by lia.
      pose proof (distance_law s c b cb b) as x.
      unfold iffP, both, below, atMost, equalN, different in x.
      assert (same : parity c = parity b).
      { destruct (Nat.eq_dec (parity c) (parity b)) as [ok|bad]; [exact ok|].
        exfalso. apply diff. symmetry. apply x. split; intro; [exact bad|lia]. }
      assert (ac : a < c).
      { pose proof (low c hc). destruct (Nat.eq_dec a c) as [e'|e']; [subst c; congruence|lia]. }
      assert (other : Sale s a 0 <> Sale s c 0).
      { intro f. pose proof (distance_law s a c ac 0) as y.
        unfold iffP, both, below, atMost, equalN, different in y.
        apply y in f. apply (Nat.nlt_0_r a). apply (proj1 (proj2 f ltac:(congruence))). }
      pose proof (first c (conj hc other)). lia. }
    exists a,b,c. refine (conj ha (conj hb (conj hc (conj ab (conj bc (conj flip _)))))).
    intro same. apply diff. apply (distance_law s b c bc b).
    unfold both, below, atMost, different. split.
    + intros [lt _]. exfalso. exact (Nat.lt_irrefl _ lt).
    + intro ne'. contradiction.
  - intros [a [b [c [ha [hb [hc [ab [bc [x y]]]]]]]]] i hi.
    pose proof (distance_law s a b ab i) as d.
    pose proof (distance_law s b c bc i) as e.
    unfold iffP, both, below, atMost, equalN, different in d,e.
    unfold below in ab,bc. unfold different in x,y.
    destruct (Nat.le_gt_cases i b).
    + exists b,c. split; [exact hb|]. split; [exact hc|].
      intro h. apply e in h. lia.
    + exists a,b. split; [exact ha|]. split; [exact hb|].
      intro h. apply d in h. lia.
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros m s hs p q.
  exact (conj (known_law m s hs (Join p q)) (unseen_law m s (Join p q))).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros m big s hs. change (4 < m) in big. unfold Num in *.
  split; [apply unseen_law|split; [apply unseen_law|apply (known_law m s hs)]].
  - exists 0,1,2. unfold Accept,Window,both,below,onBit,different.
    repeat split; first [reflexivity|discriminate|lia].
  - exists 2,3,4. unfold Accept,Window,both,below,onBit,different.
    repeat split; first [reflexivity|discriminate|lia].
  - exists 2. split; [split; [unfold below; lia|reflexivity]|].
    intros j [_ pick].
    unfold onBit, Join, Window, andBit, leBit, plus, zero, two in pick.
    repeat rewrite Bool.andb_true_iff in pick. repeat rewrite Nat.leb_le in pick.
    unfold equalN. lia.
Qed.

Theorem complement_law : ComplementLaw.
Proof.
  intros s hs j i. unfold below,two in hs.
  unfold equalN, Sale, plus, parity, one, flipN. unfold Num in *.
  half (s+j+i+passed i j). half (1-s+j+i+passed i j). lia.
Qed.

Theorem alone_law : AloneLaw.
Proof.
  intros m s hs j r hr. unfold below,two in hs,hr. unfold Num in *.
  assert (swap : Second s r = Second (flipN s) (flipN r)).
  { unfold Second,flipN,parity,plus. half (s+r). half (1-s+(1-r)). lia. }
  split.
  - intro i. exact (iff_refl _).
  - rewrite swap. intro i. exact (iff_refl _).
Qed.

Lemma after_ne (m j : nat) (hm : 2 < m) (hj : j < m) : After m j <> j.
Proof. unfold After, pickN, nextN, zero. destruct (Nat.eqb_spec (S j) m); lia. Qed.

Lemma no_two_cycle (m j k : nat) (hm : 2 < m) (hj : j < m) (hk : k < m) :
    j = After m k -> k <> After m j.
Proof.
  unfold After, pickN, nextN, zero.
  destruct (Nat.eqb_spec (S j) m), (Nat.eqb_spec (S k) m); lia.
Qed.

Theorem read_mask_law : ReadMaskLaw.
Proof.
  intros m hm j hj k hk r hr t ht. unfold below,two in hm,hj,hk,hr,ht.
  unfold Num in *. split.
  - intro same.
    pose proof (proj1 (same j) (or_introl eq_refl)) as a.
    pose proof (proj2 (same k) (or_introl eq_refl)) as b.
    assert (e : j=k).
    { destruct a as [e|[_ f]]; [exact e|].
      destruct b as [e|[_ g]]; [symmetry; exact e|].
      exfalso. exact (no_two_cycle m j k hm hj hk f g). }
    subst k. split; [reflexivity|].
    pose proof (same (After m j)) as h.
    pose proof (after_ne m j hm hj) as ne.
    unfold Shows,iffP,one,both,either,equalN in h. unfold equalN. lia.
  - intros [a b]. unfold equalN in a,b. subst k t. intro i. exact (iff_refl _).
Qed.

Theorem together_law : TogetherLaw.
Proof.
  intros m hm j hj k hk s hs t ht r hr u hu left right.
  destruct (proj1 (read_mask_law m hm j hj k hk _ hr _ hu) left) as [e same].
  assert (bit : forall a b, below (Second a b) two).
  { intros a b. unfold below,two,Second,parity. apply Nat.mod_upper_bound. lia. }
  destruct (proj1 (read_mask_law m hm j hj k hk _ (bit s r) _ (bit t u)) right) as [_ h].
  split; [exact e|]. unfold equalN, First in same. subst u.
  unfold equalN, Second, parity, plus in h. unfold equalN.
  unfold below,two in hs,ht. unfold Num in *. half (s+r). half (t+r). lia.
Qed.

Theorem fair_law : FairLaw.
Proof.
  intros s hs. change (s < 2) in hs. unfold Num in *.
  assert (s=0 \/ s=1) by lia. destruct H; subst; split; reflexivity.
Qed.

Lemma small (m s : nat) (p : Mask) (short : m <= 4) (h : Unseen m s p) :
    Accept m p 1 /\ Accept m p 2.
Proof.
  destruct (proj1 (unseen_law m s p) h) as [a [b [c [ha [hb [hc [ab [bc [x y]]]]]]]]].
  assert (bound : c < m) by exact (proj1 hc).
  unfold below in ab,bc. unfold different, parity in x,y. unfold Num in *.
  half a. half b. half c.
  assert (middle : (a = 1 \/ b = 1) /\ (b = 2 \/ c = 2)) by lia.
  split.
  - destruct (proj1 middle); subst; assumption.
  - destruct (proj2 middle); subst; assumption.
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros m s hs. split.
  - intros [p [q [left [right leak]]]].
    destruct (Nat.lt_ge_cases 4 m) as [big|short]; [exact big|].
    destruct (small m s p short left) as [a b].
    destruct (small m s q short right) as [c d].
    destruct (proj1 (known_law m s hs _) leak) as [j [_ only]].
    assert (inside : forall i, Accept m p i -> Accept m q i -> Accept m (Join p q) i).
    { intros i [hi hp] [_ hq]. split; [exact hi|].
      apply andb_true_iff. now split. }
    pose proof (only 1 (inside 1 a c)) as e.
    pose proof (only 2 (inside 2 b d)) as f.
    unfold equalN in e,f. congruence.
  - intro big. exists (Window zero),(Window two). exact (witness_law m big s hs).
Qed.

Lemma balance (s i : nat) (hs : s < 2) (w : nat -> nat) (m : nat) :
    Count m s w i + Count m s w (S i) + (if i <? m then w i else 0) =
      Total m w + (if i <? m then w i * (s+s) else 0).
Proof.
  unfold Count, Total, times.
  induction m as [|m ih].
  - destruct (Nat.ltb_spec0 i 0); [lia|reflexivity].
  - cbn [accumulate].
    pose proof (edge_law s hs m i) as e.
    unfold nextN, equalN, plus, pickN, one in e.
    pose proof (f_equal (fun t => w m * t) e) as weight.
    cbn beta in weight. rewrite Nat.mul_add_distr_l in weight.
    destruct (Nat.eqb_spec i m).
    + subst i. destruct (Nat.ltb_spec0 m m), (Nat.ltb_spec0 m (S m)); lia.
    + rewrite Nat.mul_1_r in weight.
      destruct (Nat.ltb_spec0 i m), (Nat.ltb_spec0 i (S m)); lia.
Qed.

Theorem odds_law : OddsLaw.
Proof.
  intros m s hs w v p prior mask [mass same] j hj.
  apply mask; [exact hj|].
  pose proof (prior j hj) as positive.
  pose proof (balance s j hs w m) as a.
  pose proof (balance s j hs v m) as b.
  unfold below, two in hs. unfold below in hj.
  pose proof (same j) as e.
  pose proof (e (Nat.lt_le_incl _ _ hj)) as e1.
  pose proof (same (S j) hj) as e2.
  unfold equalN in e1,e2,mass.
  rewrite e1,e2,mass in a.
  unfold below,zero in positive |- *. unfold Num in *.
  destruct (Nat.ltb_spec0 j m); [|lia].
  assert (s = 0 \/ s = 1) by lia.
  destruct H; subst s; lia.
Qed.

Theorem joint_law : JointLaw.
Proof.
  intros m w. split.
  - intros [existsCard h]. split; [exact existsCard|].
    intros j s k t x y.
    assert (bound : j < m) by exact (proj1 (proj2 x)).
    pose proof (h j s k t x y j (Nat.lt_le_incl _ _ bound)) as a.
    pose proof (h j s k t x y (S j) bound) as b.
    pose proof (edge_law s (proj1 x) j j) as p.
    pose proof (edge_law t (proj1 y) k j) as q.
    unfold both,equalN. unfold equalN,nextN,plus,pickN,one in a,b,p,q.
    unfold Num in *. rewrite Nat.eqb_refl in p. destruct (Nat.eqb_spec j k); lia.
  - intros [existsCard h]. split; [exact existsCard|].
    intros j s k t x y i _. destruct (h j s k t x y) as [a b].
    unfold equalN in a,b. subst k t. reflexivity.
Qed.

Theorem no_bell_law : NoBellLaw.
Proof.
  intros m p [j h] i. exists j. split; [exact h|].
  pose proof (complement_law 0 (Nat.lt_0_succ 1) j i) as a.
  change (Sale 0 j i + Sale 1 j i = 1) in a.
  change (Sale 0 j i <> Sale 1 j i). unfold Num in *. lia.
Qed.

Lemma ring_seam (m j s : nat) (odd : m mod 2 = 1) (jfit : j < m) :
    Sale s j m = Sale s j 0.
Proof.
  unfold Sale, parity, plus, passed.
  half m. half (s+j+m+(if m <=? j then 0 else 1)).
  half (s+j+0+(if 0 <=? j then 0 else 1)).
  destruct (Nat.leb_spec0 m j), (Nat.leb_spec0 0 j); lia.
Qed.
