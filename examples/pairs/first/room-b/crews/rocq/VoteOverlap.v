From Stdlib Require Import List Arith Bool Lia PeanoNat.
Import ListNotations.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition mask := list bool.
Fixpoint wt (s:mask) : nat :=
 match s with [] => 0 | h::t => (if h then 1 else 0) + wt t end.
Fixpoint hit (s t:mask) : nat :=
 match s,t with a::x,b::y => (if a && b then 1 else 0) + hit x y | _,_ => 0 end.
Definition crew n k (x:mask) := length x=n /\ wt x=k.
Definition codes (b:nat) := 2^b.
Fixpoint binom n k : nat :=
 match n,k with
 | _,0 => 1 | 0,S _ => 0 | S i,S j => binom i j + binom i (S j)
 end.
Definition askAll n k r b :=
 exists (tag:mask->nat) (test:nat->mask->bool),
 (forall x, crew n k x -> tag x < codes b) /\
 forall x y, crew n k x -> crew n r y -> (test (tag x) y=true <-> hit x y=k).
Definition sends n k b c :=
 exists (left right:mask->nat) (answer:nat->nat->nat),
 (forall x, crew n k x -> left x < codes b) /\
 (forall y, crew n k y -> right y < codes c) /\
 forall x y, crew n k x -> crew n k y -> answer (left x) (right y)=hit x y.
Definition report k b c := sends 17 k b c.
Definition pooled k b :=
 exists (tag:mask->mask->nat) (answer:nat->nat),
 forall x y, crew 17 k x -> crew 17 k y ->
 tag x y < codes b /\ answer (tag x y)=hit x y.

Definition PanelLaw : Prop :=
allN (fun n => allN (fun k => allN (fun r => allN (fun b =>
 implies (leN k r) (implies (ltN r n) (iffP (askAll n k r b) (leN (binom n k) (codes b))))))))
.

Definition SidesLaw : Prop :=
allN (fun b => allN (fun c =>
 iffP (report 8 b c) (both (leN 15 b) (leN 15 c))))
.

Definition JointLaw : Prop :=
allN (fun b => iffP (pooled 8 b) (leN 4 b))
.

Definition NearLaw : Prop :=
allN (fun b => allN (fun c =>
 iffP (report 16 b c) (both (leN 5 b) (leN 5 c))))
.

Definition NarrowLaw : Prop :=
allN (fun b => iffP (pooled 16 b) (leN 1 b))
.

Definition EqualLaw : Prop :=
allN (fun k => implies (ltN k 17) (allN (fun b => allN (fun c =>
 iffP (report k b c) (both (askAll 17 k k b) (askAll 17 k k c))))))
.

Lemma stats x y : length x = length y ->
  hit x y = hit y x /\ hit x y <= wt x /\ hit x y <= wt y /\
  wt x + wt y <= length x + hit x y /\
  (hit x y = wt x -> wt x = wt y -> x=y).
Proof.
  revert y; induction x as [|a x ih]; intros [|b y] e; try discriminate.
  - cbn. auto.
  - cbn in e. destruct (ih y ltac:(lia)) as [sym [u [v [lo f]]]].
    destruct a,b; cbn; repeat split; try lia; intros; f_equal; apply f; lia.
Qed.

Lemma self x : hit x x = wt x.
Proof. induction x as [|[|] x ih]; cbn; congruence. Qed.

Lemma full x : wt x <= length x.
Proof. induction x as [|[|] x ih]; cbn; lia. Qed.

(* Complete any subset to r yes votes. *)
Lemma pad x r : wt x <= r -> r <= length x ->
  exists p, crew (length x) r p /\ hit x p=wt x.
Proof.
  revert r. induction x as [|a x ih]; intros r low high.
  - exists []. cbn in high. unfold crew. cbn. repeat split; lia.
  - cbn in high. destruct (Nat.eq_dec (wt (a::x)) r) as [e|ne].
    + exists (a::x). split; [split;auto|apply self].
    + cbn in low,ne. destruct r; [lia|].
      destruct (ih r ltac:(lia) ltac:(lia)) as [p [[lp wp] hp]].
      exists (true::p). unfold crew. destruct a; cbn; repeat split; lia.
Qed.

(* Preserve a missing member of y while filling out x. *)
Lemma avoid x y r : length x=length y -> wt x <= r -> r < length x ->
  hit y x < wt y ->
  exists p, crew (length x) r p /\ hit x p=wt x /\ hit y p<wt y.
Proof.
  revert y r. induction x as [|a x ih]; intros [|b y] r e l u miss; try discriminate; try (cbn in *;lia).
  destruct (Nat.eq_dec (wt (a::x)) r) as [eq|ne].
  - exists (a::x). unfold crew. auto using self.
  - cbn in e,u,miss,l,ne. destruct r; [lia|].
    destruct (Nat.eq_dec (hit y x) (wt y)) as [ok|no].
    + destruct a,b; cbn in *; try lia.
      destruct (pad x (S r) ltac:(lia) ltac:(lia)) as [p [[len size] hx]].
      destruct (stats y p ltac:(lia)) as [_ [h _]].
      exists (false::p). unfold crew. cbn. repeat split; lia.
    + destruct (stats y x ltac:(lia)) as [_ [le _]].
      destruct (ih y r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [p [[lp wp] [hp bad]]].
      exists (true::p). unfold crew. destruct a,b; cbn; repeat split; lia.
Qed.

Fixpoint allSets n k : list mask :=
 match n,k with
 | 0,0 => [[]] | 0,S _ => []
 | S m,0 => map (cons false) (allSets m 0)
 | S m,S j => map (cons true) (allSets m j) ++ map (cons false) (allSets m (S j))
 end.

Lemma coded {X Y:Type} (f:X->Y) xs : NoDup xs ->
  (forall a b, In a xs -> In b xs -> f a=f b -> a=b) -> NoDup (map f xs).
Proof.
  intro nd. induction nd as [|x xs nx nd ih]; intros inj.
  - constructor.
  - cbn. constructor.
    + intros inside. apply in_map_iff in inside as [a [e mem]]. apply nx.
      replace x with a; [assumption|]. apply inj; try assumption; cbn;auto.
    + apply ih. intros; apply inj; try assumption; cbn;auto.
Qed.

Lemma list_ok n k : NoDup (allSets n k).
Proof.
  revert k. induction n; intros [|k]; cbn [allSets].
  - repeat constructor; cbn;auto.
  - constructor.
  - apply coded; [apply IHn|intros;congruence].
  - apply NoDup_app; try (apply coded; [apply IHn|intros;congruence]).
    intros a x y. apply in_map_iff in x as [u [e _]]. apply in_map_iff in y as [v [f _]]. congruence.
Qed.

Lemma list_size n k : length (allSets n k) = binom n k.
Proof.
  revert k. induction n; intros [|k]; cbn [allSets binom]; try reflexivity.
  - rewrite length_map, IHn. destruct n; reflexivity.
  - rewrite length_app, !length_map, !IHn. reflexivity.
Qed.

Lemma member n k x : In x (allSets n k) <-> crew n k x.
Proof.
  unfold crew. revert x k. induction n; intros x [|k]; cbn [allSets].
  - destruct x; cbn; intuition congruence.
  - destruct x; cbn; intuition congruence.
  - rewrite in_map_iff. split.
    + intros [a [<- mem]]. apply IHn in mem. cbn. intuition.
    + destruct x as [|[|] x]; cbn; intros [len wt]; try discriminate.
      exists x; split; [reflexivity|]. apply IHn; split;lia.
  - rewrite in_app_iff,!in_map_iff. split.
    + intros [[a [<- mem]]|[a [<- mem]]]; apply IHn in mem; cbn; intuition.
    + destruct x as [|[|] x]; cbn; intros [len wt]; try discriminate.
      * left. exists x; split; [reflexivity|]. apply IHn; split;lia.
      * right. exists x; split; [reflexivity|]. apply IHn; split;lia.
Qed.

Fixpoint findMask (x:mask) (xs:list mask) : nat :=
 match xs with
 | [] => 0
 | y::ys => if list_eq_dec Bool.bool_dec x y then 0 else S (findMask x ys)
 end.

Lemma codec x xs : In x xs -> findMask x xs < length xs /\ nth (findMask x xs) xs []=x.
Proof.
  induction xs as [|y ys ih]; [easy|]. cbn [length findMask]. intro mem.
  destruct (list_eq_dec Bool.bool_dec x y) as [->|ne]; cbn.
  - split;auto;lia.
  - destruct ih; [destruct mem;congruence|]. split; auto;lia.
Qed.

Lemma room n k b tag :
  (forall x, crew n k x -> tag x < codes b) ->
  (forall x y, crew n k x -> crew n k y -> tag x=tag y -> x=y) ->
  binom n k <= codes b.
Proof.
  intros safe inj. assert (nd : NoDup (map tag (allSets n k))).
  { apply coded; [apply list_ok|].
    intros x y u v. apply inj; now apply member. }
  assert (sub : incl (map tag (allSets n k)) (seq 0 (codes b))).
  { intros z seen. apply in_map_iff in seen as [x [<- hx]]. apply in_seq. split; [lia|].
    apply safe; now apply member. }
  pose proof (NoDup_incl_length nd sub). now rewrite length_map, length_seq, list_size in *.
Qed.

Lemma encode n k b : binom n k <= codes b ->
 exists (tag:mask->nat) (undo:nat->mask),
   (forall x, crew n k x -> tag x < codes b) /\ (forall x, crew n k x -> undo (tag x)=x).
Proof.
  intro cap. exists (fun x=>findMask x (allSets n k)),(fun i=>nth i (allSets n k) []).
  split; intros x p; apply member in p; destruct (codec _ _ p) as [lt eq].
  - rewrite list_size in lt. lia.
  - assumption.
Qed.

Theorem panel_law : PanelLaw.
Proof.
  intros n k r b low high. unfold leN, ltN in *. split.
  - intros [tag [test [bound ok]]]. apply (room n k b tag bound).
    intros x y cx cy eq. destruct cx as [lx wx]. destruct cy as [ly wy].
    destruct (stats y x ltac:(lia)) as [_ [le [_ [_ all]]]].
    destruct (Nat.eq_dec (hit y x) (wt y)) as [full|miss].
    + symmetry. apply all; lia.
    + destruct (avoid x y r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [p [cp [pass fail]]].
      rewrite lx in cp. pose proof (proj2 (ok x p (conj lx wx) cp) ltac:(lia)) as e.
      rewrite eq in e. apply (proj1 (ok y p (conj ly wy) cp)) in e. lia.
  - intro price. destruct (encode n k b price) as [tag [undo [bound fixup]]].
    exists tag, (fun i y=> hit (undo i) y =? k). split; [assumption|].
    intros x y cx cy. rewrite fixup by assumption. apply Nat.eqb_eq.
Qed.

Lemma sends_iff n k b c :
  sends n k b c <-> binom n k <= codes b /\ binom n k <= codes c.
Proof.
  split.
  - intros [left [right [read [u [v ok]]]]]. split.
    + apply (room n k b left u). intros x y p q eq.
      pose proof (ok x y p q) as h. rewrite eq,ok,self in h by assumption.
      destruct p,q. destruct (stats x y ltac:(lia)) as [_ [_ [_ [_ same]]]]. apply same;lia.
    + apply (room n k c right v). intros x y p q eq.
      pose proof (ok x y p q) as h. rewrite <-eq,ok,self in h by assumption.
      destruct p,q. destruct (stats x y ltac:(lia)) as [_ [_ [_ [_ same]]]]. apply same;lia.
  - intros [u v]. destruct (encode n k b u) as [s [p [ls ds]]].
    destruct (encode n k c v) as [t [q [lt_ dt]]].
    exists s,t,(fun i j => hit (p i) (q j)). split; [assumption|].
    split; [assumption|]. intros x y a d. now rewrite ds,dt.
Qed.

Theorem equal_law : EqualLaw.
Proof.
  intros k l b c. unfold iffP, both, report.
  rewrite sends_iff, (panel_law 17 k k b (Nat.le_refl _) l), (panel_law 17 k k c (Nat.le_refl _) l).
  reflexivity.
Qed.

Lemma build n k d : d<=k -> d+k<=n ->
 exists x y, crew n k x /\ crew n k y /\ k-hit x y=d.
Proof.
  revert n k. induction d; intros n k l u.
  - pose (x:=repeat true k ++ repeat false (n-k)).
    assert (w:wt x=k).
    { unfold x. generalize (n-k) as a. clear. intro a.
      induction k; [induction a; cbn;auto|cbn; now rewrite IHk]. }
    assert (p:crew n k x).
    { split; auto. unfold x. rewrite length_app,!repeat_length. lia. }
    exists x,x. rewrite self,w. repeat split; try apply p; lia.
  - destruct (IHd (n-2) (k-1) ltac:(lia) ltac:(lia)) as [x [y [[lx wx] [[ly' wy] eq]]]].
    destruct (stats x y ltac:(lia)) as [_ [u1 _]].
    exists (true::false::x),(false::true::y). unfold crew. cbn. repeat split;lia.
Qed.

Lemma pooled_iff k b : k<=17 -> (pooled k b <-> S (Nat.min k (17-k)) <= codes b).
Proof.
  intro hi. split.
  - intros [t [read law]].
    assert (sub: incl (seq 0 (S (Nat.min k (17-k)))) (map (fun i=>k-read i) (seq 0 (codes b)))).
    { intros d mem. apply in_seq in mem.
      destruct (build 17 k d ltac:(lia) ltac:(lia)) as [x [y [cx [cy e]]]].
      specialize (law x y cx cy). apply in_map_iff. exists (t x y).
      split; [now rewrite (proj2 law)|apply in_seq;lia]. }
    pose proof (NoDup_incl_length (seq_NoDup _ _) sub) as h.
    now rewrite length_map,!length_seq in h.
  - intros enough. exists (fun x y=>k-hit x y),(fun i=>k-i).
    intros x y [lx wx] [ly_ wy].
    destruct (stats x y ltac:(lia)) as [_ [u [v [l _]]]]. split;lia.
Qed.

Lemma bracket n p : codes p < n -> n <= codes (S p) ->
 forall b, n <= codes b <-> S p <= b.
Proof.
  unfold codes. intros l u b. split.
  - intro h. 
    apply (proj2 (Nat.pow_lt_mono_r_iff 2 p b ltac:(lia))). lia.
  - intro h. apply Nat.le_trans with (2^S p); [exact u|].
    apply Nat.pow_le_mono_r; lia.
Qed.

Lemma price8 b : binom 17 8 <= codes b <-> 15 <= b.
Proof. apply (bracket _ 14); apply Nat.leb_le; vm_compute; reflexivity. Qed.
Lemma price16 b : binom 17 16 <= codes b <-> 5 <= b.
Proof. apply (bracket _ 4); apply Nat.leb_le; vm_compute; reflexivity. Qed.

Theorem sides_law : SidesLaw.
Proof. intros b c. unfold report, iffP, both, leN. rewrite sends_iff, !price8. reflexivity. Qed.
Theorem near_law : NearLaw.
Proof. intros b c. unfold report, iffP, both, leN. rewrite sends_iff, !price16. reflexivity. Qed.
Theorem joint_law : JointLaw.
Proof.
  intro b. unfold iffP, leN. rewrite pooled_iff by lia.
  apply (bracket _ 3); cbv; lia.
Qed.
Theorem narrow_law : NarrowLaw.
Proof.
  intro b. unfold iffP, leN. rewrite pooled_iff by lia.
  apply (bracket _ 0); cbv; lia.
Qed.
