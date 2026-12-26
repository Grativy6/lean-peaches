From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers.

Definition three := 3.
Definition five := 5.
Definition seven := 7.
Definition eight := 8.
Definition nine := 9.
Definition seventeen := 17.
Definition notBit (b : bool) := negb b.
Definition orBit (a b : bool) := orb a b.
Definition eqBit (a b : nat) := Nat.eqb a b.
Definition asN (a : bool) := if a then 1 else 0.
Definition someWorld (p : (nat -> Mask) -> Prop) := exists f, p f.
Definition offBit (b : bool) := b = false.
Definition deniedP (p : Prop) := ~p.

Fixpoint everyBit (n : nat) (p : Mask) : bool :=
  match n with 0 => true | S k => andb (everyBit k p) (p k) end.

Definition Keep : nat -> (nat -> Mask) -> nat -> Mask :=
fun d f h j => everyBit d (fun i => orBit (eqBit i h) (f i j))
.

Definition Width : nat -> Mask -> nat :=
fun m p => accumulate m (fun j => asN (p j))
.

Definition Breaks : nat -> nat -> nat -> (nat -> Mask) -> Prop :=
fun m d s f =>
  both (allN (fun h => implies (below h d) (Unseen m s (Keep d f h))))
    (Known m s (Keep d f d))
.

Definition Limit : nat -> nat -> nat -> (nat -> Mask) -> Prop :=
fun m d b f => allN (fun i => implies (below i d) (atMost (Width m (f i)) b))
.

Definition Band : nat -> Mask :=
fun a j => andBit (leBit a j) (leBit j (nextN a))
.

Definition Weave : nat -> nat -> Mask :=
fun d i j =>
  andBit (leBit j (plus d d)) (notBit (Band (nextN (plus i i)) j))
.

Definition TestLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (allWorld (fun f =>
    iffP (Breaks m d s f)
      (both (allN (fun h => implies (below h d) (Zigzag m (Keep d f h))))
        (One m (Keep d f d))))))))
.

Definition PriceLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (allWorld (fun f => implies (Breaks m d s f)
    (both (below (plus d d) m)
      (allN (fun i => implies (below i d)
        (atMost (plus d d) (nextN (Width m (f i))))))))))))
.

Definition WeaveLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (implies (below zero d) (implies (below (plus d d) m)
    (both (Breaks m d s (Weave d))
      (allN (fun i => implies (below i d)
        (equalN (nextN (Width m (Weave d i))) (plus d d))))))))))
.

Definition SharpLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => allN (fun b =>
  implies (below zero d) (implies (below s two)
    (iffP (someWorld (fun f => both (Breaks m d s f) (Limit m d b f)))
      (both (below (plus d d) m) (atMost (plus d d) (nextN b)))))))))
.

Definition Interval : nat -> Mask -> Prop :=
fun m p =>
  allN (fun i => allN (fun j => allN (fun k =>
    implies (Accept m p i) (implies (Accept m p k)
      (implies (atMost i j) (implies (atMost j k) (onBit (p j))))))))
.

Definition StraightLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (implies (below two d) (allWorld (fun f =>
    implies (allN (fun i => implies (below i d) (Interval m (f i))))
      (deniedP (Breaks m d s f))))))))
.

Definition LastWidth : nat -> nat -> nat -> nat :=
fun s r t => parity (plus (plus s r) t)
.

Definition FlipLaw : Prop :=
allN (fun s => allN (fun r => allN (fun t =>
  implies (below s two) (implies (below r two) (implies (below t two)
    (both (equalN (LastWidth s r t) (LastWidth (flipN s) (flipN r) t))
      (both (equalN (LastWidth s r t) (LastWidth (flipN s) r (flipN t)))
        (different (LastWidth s r t) (LastWidth (flipN s) r t)))))))))
.

Definition CoinLaw : Prop :=
allN (fun m => implies (below two m)
  (allN (fun j => implies (below j m)
    (allN (fun k => implies (below k m)
      (allN (fun s => implies (below s two)
        (allN (fun t => implies (below t two)
          (allN (fun a => implies (below a two)
            (allN (fun b => implies (below b two)
              (allN (fun u => implies (below u two)
                (allN (fun v => implies (below v two)
                  (implies (Same m j a k u)
                    (implies (Same m j b k v)
                      (implies (Same m j (LastWidth s a b) k (LastWidth t u v))
                        (both (equalN j k) (equalN s t))))))))))))))))))))))
.

Definition ThreeLaw : Prop :=
allN (fun m => allN (fun b => allN (fun s => implies (below s two)
  (iffP (someWorld (fun f => both (Breaks m three s f) (Limit m three b f)))
    (both (atMost seven m) (atMost five b))))))
.

Definition EightLaw : Prop :=
allN (fun s => implies (below s two)
  (both (Breaks seventeen eight s (Weave eight))
    (deniedP (someWorld (fun f => Breaks seventeen nine s f)))))
.

Definition Selected : nat -> (nat -> Mask) -> Mask -> Mask :=
fun d f p j => everyBit d (fun i => orBit (notBit (p i)) (f i j))
.

Definition SubLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s =>
  allWorld (fun f => implies (Breaks m d s f)
    (allMask (fun p => allN (fun h => implies (below h d)
      (implies (offBit (p h)) (Unseen m s (Selected d f p))))))))))
.

Definition Matches : nat -> nat -> nat -> nat -> nat -> nat -> nat :=
fun h s u v a b =>
  times (pickN (pickN h zero b a) u one zero)
    (pickN (pickN h two b (LastWidth s a b)) v one zero)
.

Definition Tickets : nat -> nat -> nat -> nat -> nat :=
fun h s u v =>
  plus (plus (Matches h s u v zero zero) (Matches h s u v zero one))
    (plus (Matches h s u v one zero) (Matches h s u v one one))
.

Definition BalanceLaw : Prop :=
allN (fun h => allN (fun s => allN (fun u => allN (fun v =>
  implies (below h three) (implies (below s two)
    (implies (below u two) (implies (below v two)
      (equalN (Tickets h s u v) one))))))))
.

Definition Reading : nat -> nat -> nat -> nat -> nat -> nat -> Prop :=
fun h s u v a b =>
  either (both (equalN h zero) (both (equalN b u) (equalN (LastWidth s a b) v)))
    (either (both (equalN h one) (both (equalN a u) (equalN (LastWidth s a b) v)))
      (both (equalN h two) (both (equalN a u) (equalN b v))))
.

Definition MatchLaw : Prop :=
allN (fun h => implies (below h three)
  (allN (fun s => allN (fun u => allN (fun v => allN (fun a => allN (fun b =>
    iffP (equalN (Matches h s u v a b) one) (Reading h s u v a b))))))))
.

Lemma bits (d : nat) (p : Mask) :
  everyBit d p = true <-> forall i, i < d -> p i = true.
Proof.
  induction d as [|d ih].
  - split; [intros _ i lt; lia | reflexivity].
  - cbn [everyBit]. rewrite Bool.andb_true_iff, ih. split.
    + intros [h e] i hi. destruct (Nat.eq_dec i d) as [eq|ne].
      * now subst.
      * apply h. lia.
    + intro h. split; [intros i hi|]; apply h; lia.
Qed.

Theorem keep_iff (d : nat) (f : nat -> Mask) (h j : nat) :
    Keep d f h j = true <-> forall i, i < d -> i <> h -> f i j = true.
Proof.
  unfold Keep. rewrite bits. unfold orBit, eqBit. split.
  - intros e i hi ne. specialize (e i hi).
    apply Bool.orb_true_iff in e. rewrite Nat.eqb_eq in e. tauto.
  - intros e i hi. apply Bool.orb_true_iff.
    rewrite Nat.eqb_eq. destruct (Nat.eq_dec i h); [now left|right; now apply e].
Qed.

Theorem all_iff (d : nat) (f : nat -> Mask) (j : nat) :
    Keep d f d j = true <-> forall i, i < d -> f i j = true.
Proof.
  rewrite keep_iff. split.
  - intros h i hi. apply h; lia.
  - intros h i hi _. now apply h.
Qed.

Theorem test_law : TestLaw.
Proof.
  intros m d s hs f. split.
  - intros [h k]. split.
    + intros i hi. apply (proj1 (unseen_law m s _)). exact (h i hi).
    + exact (proj1 (known_law m s hs _) k).
  - intros [h k]. split.
    + intros i hi. apply (proj2 (unseen_law m s _)). exact (h i hi).
    + exact (proj2 (known_law m s hs _) k).
Qed.

Lemma step (p : Mask) (m : nat) :
    Width (S m) p = Width m p + asN (p m).
Proof. reflexivity. Qed.

Lemma mono (p q : Mask) (m : nat) (sub : forall j, j < m -> q j = true -> p j = true) :
    Width m q <= Width m p.
Proof.
  induction m as [|m ih]; [reflexivity|].
  rewrite step, step.
  assert (g : forall j, j < m -> q j = true -> p j = true) by (intros j hj; apply sub; lia).
  specialize (ih g).
  specialize (sub m ltac:(lia)). unfold asN.
  destruct (q m), (p m); try lia; intuition discriminate.
Qed.

Lemma extra (p q : Mask) (m k : nat)
    (sub : forall j, j < m -> q j = true -> p j = true)
    (hk : k < m) (a : p k = true) (b : q k = false) :
    Width m q + 1 <= Width m p.
Proof.
  induction m as [|m ih]; [lia|]. rewrite step,step.
  assert (g : forall j, j < m -> q j = true -> p j = true)
    by (intros j hj; apply sub; lia).
  destruct (Nat.eq_dec k m) as [e|e].
  - subst k. rewrite a,b. pose proof (mono _ _ m g). cbn [asN]. lia.
  - specialize (ih g ltac:(lia)). specialize (sub m ltac:(lia)).
    unfold asN. destruct (q m), (p m); try lia; intuition discriminate.
Qed.

Lemma drop_two (p q : Mask) (m a b : nat)
    (sub : forall j, j < m -> q j = true -> p j = true)
    (ha : a < m) (hb : b < m) (ne : a <> b)
    (pa : p a = true) (pb : p b = true) (qa : q a = false) (qb : q b = false) :
    Width m q + 2 <= Width m p.
Proof.
  set (r := fun j => if Nat.eqb j a then true else q j).
  assert (x : Width m q + 1 <= Width m r).
  { apply (extra _ _ _ a); try assumption.
    - intros j _ yes. unfold r. rewrite yes. now destruct (j =? a).
    - unfold r. now rewrite Nat.eqb_refl. }
  assert (y : Width m r + 1 <= Width m p).
  { apply (extra _ _ _ b); try assumption.
    - intros j hj. unfold r. destruct (Nat.eqb_spec j a) as [e|e].
      + subst. now intros.
      + exact (sub j hj).
    - unfold r. destruct (Nat.eqb_spec b a); [congruence|assumption]. }
  lia.
Qed.

Definition Escapes (m d : nat) (f : nat -> Mask) (h j : nat) :=
   j < m /\ f h j = false /\ forall i, i < d -> i <> h -> f i j = true.

Theorem two_returns (m d s : nat) (f : nat -> Mask) (hs : s < 2)
    (leak : Breaks m d s f) (h : nat) (hh : h < d) :
    exists a b, a <> b /\ Escapes m d f h a /\ Escapes m d f h b.
Proof.
  destruct (proj1 (test_law m d s hs f) leak) as [z [x [hx only]]].
  assert (restore : forall j, Accept m (Keep d f h) j -> j <> x -> Escapes m d f h j).
  { intros j [fit p] ne. unfold onBit in p. pose proof (proj1 (keep_iff _ _ _ _) p) as others. clear p. rename others into p.
    split; [exact fit|]. split; [|exact p].
    destruct (f h j) eqn:v; [|reflexivity].
    exfalso. apply ne. apply only. split; [exact fit|].
    apply (proj2 (all_iff _ _ _)). intros i hi.
    destruct (Nat.eq_dec i h); [now subst i|now apply p]. }
  destruct (z h hh) as [a [b [c [ha [hb [hc [ab [bc _]]]]]]]].
  unfold below in ab,bc. unfold Num in *.
  destruct (Nat.eq_dec a x) as [left|left].
  - exists b,c. split; [lia|]. split; apply restore; (assumption || lia).
  - destruct (Nat.eq_dec b x) as [mid|mid].
    + exists a,c. split; [lia|]. split; apply restore; (assumption || lia).
    + exists a,b. split; [lia|]. split; apply restore; (assumption || lia).
Qed.

Definition base (d : nat) (f : nat -> Mask) (i : nat) : Mask :=
  if i <? d then f i else fun _ => true.
Definition stage (d : nat) (f : nat -> Mask) (i t : nat) : Mask :=
  fun j => andb (base d f i j) (Keep t f t j).

Lemma at_stage (d : nat) (f : nat -> Mask) (i t j : nat) :
    stage d f i t j = true <->
    (i < d -> f i j = true) /\ forall h, h < t -> f h j = true.
Proof.
  unfold stage,base. rewrite andb_true_iff, all_iff.
  destruct (Nat.ltb_spec0 i d); [tauto|].
  assert (i < d -> f i j = true) by (intros; lia). tauto.
Qed.

Lemma width_all (m : nat) : Width m (fun _ => true) = m.
Proof.
  induction m as [|m ih]; [reflexivity|].
  rewrite step, ih. cbn [asN]. lia.
Qed.

Lemma loss (m d s : nat) (f : nat -> Mask) (hs : s < 2)
    (leak : Breaks m d s f) (i t : nat) (ht : t <= d) :
    Width m (stage d f i t) + 2*t <= Width m (base d f i) + (if i <? t then 2 else 0).
Proof.
  induction t as [|t ih].
  - assert (sub : forall j, j < m -> stage d f i 0 j = true -> base d f i j = true).
    { intros j _ h. apply andb_true_iff in h. exact (proj1 h). }
    pose proof (mono _ _ m sub). destruct (i <? 0); lia.
  - specialize (ih ltac:(lia)).
    assert (sub : forall j, j < m -> stage d f i (S t) j = true -> stage d f i t j = true).
    { intros j _ h. apply at_stage in h. apply at_stage.
      destruct h as [x y]. split; [exact x | intros; apply y; lia]. }
    destruct (Nat.eq_dec i t) as [skip|skip].
    + pose proof (mono _ _ m sub).
      destruct (Nat.ltb_spec0 i t), (Nat.ltb_spec0 i (S t)); lia.
    + assert (gain : forall j, Escapes m d f t j ->
                  stage d f i t j = true /\ stage d f i (S t) j = false).
      { intros j [_ [no yes]]. split.
        - apply at_stage. split; [intros; now apply yes|intros; apply yes; lia].
        - destruct (stage d f i (S t) j) eqn:e; [|reflexivity].
          apply at_stage in e. destruct e as [_ e]. specialize (e t ltac:(lia)). congruence. }
      destruct (two_returns m d s f hs leak t ht) as [a [b [ne [ha hb]]]].
      destruct (gain a ha) as [pa qa]. destruct (gain b hb) as [pb qb].
      pose proof (drop_two _ _ m a b sub (proj1 ha) (proj1 hb) ne pa pb qa qb).
      destruct (Nat.ltb_spec0 i t), (Nat.ltb_spec0 i (S t)); lia.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros m d s hs f leak.
  destruct (proj1 (known_law m s hs _) (proj2 leak)) as [x [hx _]].
  assert (bound : forall i,
      1+2*d <= Width m (base d f i) + (if i <? d then 2 else 0)).
  { intro i. pose proof (proj1 (all_iff _ _ _) (proj2 hx)) as all.
    assert (yes : stage d f i d x = true) by (apply at_stage; split; auto).
    pose proof (extra _ (fun _ => false) m x (fun _ _ h => ltac:(discriminate))
      (proj1 hx) yes eq_refl) as lower.
    pose proof (loss m d s f hs leak i d (Nat.le_refl _)) as upper.
    unfold Num in *. lia. }
  unfold Num in *. split.
  - specialize (bound d). unfold base in bound.
    destruct (Nat.ltb_spec0 d d); [lia|]. rewrite width_all in bound.
    unfold below,plus. lia.
  - intros i hi. specialize (bound i). unfold base in bound.
    unfold below in hi. unfold atMost,plus,nextN.
    destruct (Nat.ltb_spec0 i d); lia.
Qed.

Theorem weave_iff (d i j : nat) :
    Weave d i j = true <-> j <= 2*d /\ (j < 2*i+1 \/ 2*i+2 < j).
Proof.
  unfold Weave,Band,andBit,leBit,notBit,nextN,plus.
  rewrite andb_true_iff, negb_true_iff, andb_false_iff.
  rewrite Nat.leb_le, !Nat.leb_gt. lia.
Qed.

Lemma width_prefix (m a : nat) :
    Width m (fun j => j <=? a) = Nat.min m (a+1).
Proof.
  induction m as [|m ih]; [reflexivity|].
  rewrite step, ih. unfold asN. destruct (Nat.leb_spec0 m a); lia.
Qed.

Lemma pattern (m d s : nat) (hs : s < 2) (hd : 0 < d) (hm : 2*d < m) :
    Breaks m d s (Weave d).
Proof.
  apply (proj2 (test_law _ _ _ hs _)).
  assert (first : forall h, Accept m (Keep d (Weave d) h) 0).
  { intro h. split; [unfold below; lia|].
    apply (proj2 (keep_iff _ _ _ _)). intros i hi ne. apply weave_iff. lia. }
  split.
  - intros h hh. unfold below in hh. unfold Num in *.
    exists 0,(2*h+1),(2*h+2). split; [apply first|].
    split.
    + split; [unfold below; lia|].
      apply (proj2 (keep_iff _ _ _ _)). intros i hi ne. apply weave_iff. lia.
    + split.
      * split; [unfold below; lia|].
        apply (proj2 (keep_iff _ _ _ _)). intros i hi ne. apply weave_iff. lia.
      * unfold both,below,different,parity.
        half (2*h+1). half (2*h+2). half 0. lia.
  - exists 0. split; [apply first|].
    intros j [_ hj]. pose proof (proj1 (all_iff _ _ _) hj) as all.
    pose proof (proj1 (weave_iff _ _ _) (all 0 hd)) as bound.
    unfold equalN. unfold Num in *.
    destruct (Nat.eq_dec j 0) as [e|e]; [assumption|].
    pose proof (Nat.div_mod (j-1) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (j-1) 2 ltac:(lia)).
    assert (q : (j-1)/2 < d) by lia.
    pose proof (proj1 (weave_iff _ _ _) (all _ q)). lia.
Qed.

Theorem weave_law : WeaveLaw.
Proof.
  intros m d s hs hd hm.
  unfold below,plus,zero in hd,hm. unfold Num in *.
  pose proof (pattern m d s hs hd ltac:(lia)) as leak.
  split; [exact leak|]. intros i hi. unfold below in hi. unfold Num in i.
  pose proof (proj2 (price_law m d s hs _ leak) i hi) as low.
  set (full := fun j => j <=? 2*d).
  assert (sub : forall j, j < m -> Weave d i j = true -> full j = true).
  { intros j _ h. apply Nat.leb_le. exact (proj1 (proj1 (weave_iff _ _ _) h)). }
  assert (no : forall j, 2*i+1 <= j -> j <= 2*i+2 -> Weave d i j = false).
  { intros j a b. destruct (Weave d i j) eqn:e; [|reflexivity].
    apply weave_iff in e. lia. }
  assert (yes : forall j, j <= 2*d -> full j = true).
  { intros j h. now apply Nat.leb_le. }
  pose proof (drop_two _ _ m (2*i+1) (2*i+2) sub ltac:(lia) ltac:(lia) ltac:(lia)
     (yes (2*i+1) ltac:(lia)) (yes (2*i+2) ltac:(lia)) (no (2*i+1) ltac:(lia) ltac:(lia))
     (no (2*i+2) ltac:(lia) ltac:(lia))) as bound.
  unfold full in bound. rewrite width_prefix in bound.
  unfold atMost,plus,nextN in low. unfold equalN,nextN,plus. lia.
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  intros m d s b hd hs. split.
  - intros [f [leak cost]].
    destruct (price_law _ _ _ hs _ leak) as [low each].
    split; [exact low|].
    specialize (each 0 hd). specialize (cost 0 hd).
    unfold atMost,nextN,plus in *. lia.
  - intros [fit cap].
    destruct (weave_law _ _ _ hs hd fit) as [leak every].
    exists (Weave d). split; [exact leak|]. intros i hi.
    specialize (every i hi). unfold equalN, nextN, plus in every.
    unfold atMost,plus,nextN in cap. unfold atMost. lia.
Qed.

Theorem three_law : ThreeLaw.
Proof.
  intros m b s hs. unfold three.
  pose proof (sharp_law m 3 s b ltac:(unfold below,zero;lia) hs) as h.
  unfold iffP in h |- *. rewrite h.
  unfold both,atMost,below,nextN,plus,seven,five. lia.
Qed.

Theorem eight_law : EightLaw.
Proof.
  intros s hs. split.
  - exact (proj1 (weave_law 17 8 s hs ltac:(unfold below,zero;lia) ltac:(unfold below,plus;lia))).
  - intros [f h]. pose proof (proj1 (price_law 17 9 s hs f h)) as low.
    unfold below,plus in low. lia.
Qed.

(* For a line interval, a missing point cannot lie between two present ones. *)
Lemma outside (m d : nat) (f : nat -> Mask) (ints : forall i, i < d -> Interval m (f i))
    (i j k x y z : nat) (hi : i < d) (u : i <> j) (v : i <> k)
    (hx : Escapes m d f i x) (hy : Escapes m d f j y) (hz : Escapes m d f k z) :
    ~(y <= x /\ x <= z).
Proof.
  intros [a b]. destruct hx as [_ [no _]].
  destruct hy as [fy [_ yesY]]. destruct hz as [fz [_ yesZ]].
  pose proof (ints i hi y x z (conj fy (yesY i hi u)) (conj fz (yesZ i hi v)) a b) as e.
  unfold onBit in e. congruence.
Qed.

Theorem straight_law : StraightLaw.
Proof.
  intros m d s hs big f intervals leak. unfold below,two in big. unfold Num in *.
  destruct (two_returns m d s f hs leak 0 ltac:(lia)) as [a [_ [_ [ha _]]]].
  destruct (two_returns m d s f hs leak 1 ltac:(lia)) as [b [_ [_ [hb _]]]].
  destruct (two_returns m d s f hs leak 2 big) as [c [_ [_ [hc _]]]].
  pose proof (outside m d f intervals 0 1 2 a b c ltac:(lia) ltac:(lia) ltac:(lia) ha hb hc).
  pose proof (outside m d f intervals 0 2 1 a c b ltac:(lia) ltac:(lia) ltac:(lia) ha hc hb).
  pose proof (outside m d f intervals 1 0 2 b a c ltac:(lia) ltac:(lia) ltac:(lia) hb ha hc).
  pose proof (outside m d f intervals 1 2 0 b c a ltac:(lia) ltac:(lia) ltac:(lia) hb hc ha).
  pose proof (outside m d f intervals 2 0 1 c a b big ltac:(lia) ltac:(lia) hc ha hb).
  pose proof (outside m d f intervals 2 1 0 c b a big ltac:(lia) ltac:(lia) hc hb ha).
  lia.
Qed.

Theorem flip_law : FlipLaw.
Proof.
  intros s r t hs hr ht. unfold below,two in hs,hr,ht. unfold Num in *.
  assert (a : s=0 \/ s=1) by lia.
  assert (b : r=0 \/ r=1) by lia.
  assert (c : t=0 \/ t=1) by lia.
  destruct a,b,c; subst; unfold both; repeat split; discriminate.
Qed.

Theorem coin_law : CoinLaw.
Proof.
  intros m hm j hj k hk s hs t ht a ha b hb u hu v hv x y z.
  destruct (proj1 (read_mask_law m hm j hj k hk _ ha _ hu) x) as [place l].
  destruct (proj1 (read_mask_law m hm j hj k hk _ hb _ hv) y) as [_ r].
  assert (bit : forall p q w, below (LastWidth p q w) two).
  { intros p q w. unfold below,LastWidth,parity,two. apply Nat.mod_upper_bound. lia. }
  destruct (proj1 (read_mask_law m hm j hj k hk _ (bit s a b) _ (bit t u v)) z) as [_ g].
  split; [exact place|]. unfold equalN in l,r. subst u v.
  unfold below,two in hs,ht. unfold equalN,LastWidth,parity,plus in g. unfold equalN.
  unfold Num in *. half (s+a+b). half (t+a+b). lia.
Qed.

Theorem sub_law : SubLaw.
Proof.
  intros m d s f leak p h fit skip.
  assert (lift : forall j, Accept m (Keep d f h) j -> Accept m (Selected d f p) j).
  { intros j [hj ok]. split; [exact hj|]. apply (proj2 (bits _ _)).
    intros i hi. unfold orBit,notBit. apply orb_true_iff.
    destruct (Nat.eq_dec i h) as [e|e].
    - subst i. unfold offBit in skip. now rewrite skip; left.
    - right. exact (proj1 (keep_iff _ _ _ _) ok i hi e). }
  intros i hi. destruct (proj1 leak h fit i hi) as [a [b [x [y ne]]]].
  exists a,b. exact (conj (lift a x) (conj (lift b y) ne)).
Qed.

Theorem balance_law : BalanceLaw.
Proof.
  intros h s u v hh hs hu hv.
  unfold below,three,two in *. unfold Num in *.
  assert (ph : h=0 \/ h=1 \/ h=2) by lia.
  assert (ps : s=0 \/ s=1) by lia.
  assert (pu : u=0 \/ u=1) by lia.
  assert (pv : v=0 \/ v=1) by lia.
  destruct ph as [|[|]], ps, pu, pv; subst; reflexivity.
Qed.

(* Compare the accepted coin histories with the ordered observation. *)
Theorem match_law : MatchLaw.
Proof.
  intros h hh s u v a b.
  unfold below,three in hh. unfold Num in *.
  assert (ph : h=0 \/ h=1 \/ h=2) by lia.
  unfold iffP, Matches, Reading, equalN, either, both, times, pickN, zero, one, two.
  destruct ph as [|[|]]; subst h; cbn [Nat.eqb];
    destruct (Nat.eqb_spec b u), (Nat.eqb_spec a u),
      (Nat.eqb_spec (LastWidth s a b) v), (Nat.eqb_spec b v); lia.
Qed.
