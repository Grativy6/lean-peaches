From Stdlib Require Import Arith PeanoNat List Bool Lia Wf_nat.
Import ListNotations.

Definition allN (p : nat -> Prop) := forall n, p n.
Definition someN (p : nat -> Prop) := exists n, p n.
Definition allFlag (q : (nat -> Prop) -> Prop) := forall f, q f.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition deny (p : Prop) := ~p.
Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition ltN (a b : nat) := a < b.
Definition divides := Nat.divide.
Definition square (a : nat) := a*a.
Definition indivisible n := 2<=n /\ forall a b, n=a*b -> a=1 \/ b=1.
Definition prime n :=
  (2 <=? n) && forallb (fun d => (d <? 2) || negb (n mod d =? 0)) (seq 0 n).
Definition heardOn a := prime a = true.
Fixpoint tally (f:nat -> bool) n :=
  match n with 0 => 0 | S k => tally f k + if f k then 1 else 0 end.
Definition high f x := prime (tally f (S x)).
Definition rankAt x := tally prime (S x).
Definition onThird x := prime (rankAt (rankAt x)) = true.
Definition hits f s w := tally f (s+w) - tally f s.
Definition triple (f:nat -> bool) s w :=
  forall x, s<=x -> x<s+2*w -> f (x+w) = f x.
Definition heard (f:nat -> bool) s w := exists x, s<=x /\ x<s+w /\ f x=true.
Definition lightPair s w :=
  triple prime s w /\ triple (high prime) s w /\
  heard prime s w /\ heard (high prime) s w /\ hits prime s w<6.
Definition repeats s w (f:nat -> Prop) :=
  (exists x, s<=x /\ x<s+w /\ f x) /\
  forall x, s<=x -> x<s+2*w -> (f (x+w) <-> f x).
Definition band (x : nat) := 2 + (x-5)/6.

Definition closed : nat -> Prop :=
fun n => both (leN 2 n) (allN (fun p =>
  implies (indivisible p) (implies (leN (square p) n) (deny (divides p n)))))
.

Definition strictCut : nat -> Prop :=
fun n => both (leN 2 n) (allN (fun p =>
  implies (indivisible p) (implies (ltN (square p) n) (deny (divides p n)))))
.

Definition primeSquare : nat -> Prop :=
fun n => someN (fun p => both (indivisible p) (eqN n (square p)))
.

Definition last : (nat -> Prop) -> nat -> Prop :=
fun f x => f (rankAt (rankAt x))
.

Definition PrimeLaw : Prop :=
allN (fun n => iffP (indivisible n) (closed n))
.

Definition BridgeLaw : Prop :=
allN (fun n => iffP (heardOn n) (indivisible n))
.

Definition SquareLaw : Prop :=
allN (fun n => iffP (both (strictCut n) (deny (closed n))) (primeSquare n))
.

Definition TrapLaw : Prop :=
both (strictCut 49) (deny (closed 49))
.

Definition LightLaw : Prop :=
allN (fun s => allN (fun w =>
  iffP (lightPair s w) (both (eqN s 5) (eqN w 6))))
.

Definition RankLaw : Prop :=
allN (fun x => iffP (onThird x) (last closed x))
.

Definition PlateauLaw : Prop :=
allN (fun x => implies (leN 5 x) (implies (ltN x 23)
  (eqN (rankAt (rankAt x)) (band x))))
.

Definition FilterLaw : Prop :=
allFlag (fun f => allN (fun s => allN (fun w => implies (lightPair s w)
  (iffP (repeats s w (last f)) (both (f 2) (both (f 3) (f 4)))))))
.

Definition FalseLaw : Prop :=
both (lightPair 5 6)
  (both (deny (repeats 5 6 (last closed))) (repeats 5 6 (last strictCut)))
.

Definition AtLaw : Prop :=
both (eqN (rankAt 17) 7) (both (eqN (rankAt 7) 4)
  (both (deny (onThird 17)) (last strictCut 17)))
.

Lemma failed_check n (P:nat -> bool) :
  forallb P n = false -> exists d, In d n /\ P d=false.
Proof.
  induction n as [|n rest ih]; [discriminate|]. cbn. destruct (P n) eqn:e.
  - intro bad. destruct (ih bad) as [d [h z]]. exists d. tauto.
  - intros _. exists n. tauto.
Qed.

Lemma proper n : 2<=n -> prime n=false -> exists d, 2<=d /\ d<n /\ Nat.divide d n.
Proof.
  intros big bad. unfold prime in bad. rewrite (proj2 (Nat.leb_le _ _) big) in bad.
  destruct (failed_check _ _ bad) as [d [mem fail]].
  apply in_seq in mem. apply orb_false_iff in fail as [lo div].
  apply Nat.ltb_ge in lo. apply negb_false_iff, Nat.eqb_eq, Nat.Lcm0.mod_divide in div.
  exists d. split; [assumption|]. split; [lia|assumption].
Qed.

Lemma only_one n d : indivisible n -> Nat.divide d n -> d=1 \/ d=n.
Proof.
  intros [_ pr] [k eq]. destruct (pr k d eq); [right;nia|tauto].
Qed.

Theorem bridge_law : BridgeLaw.
Proof.
  intro n. split.
  - intro h. unfold heardOn,prime in h.
    apply andb_true_iff in h as [big test]. apply Nat.leb_le in big.
    split; [assumption|]. intros a b h.
    destruct (Nat.eq_dec a 1); [tauto|]. destruct (Nat.eq_dec b 1); [tauto|].
    assert (lt : a<n) by nia.
    rewrite forallb_forall in test. specialize (test a ltac:(apply in_seq;lia)).
    apply orb_true_iff in test as [tiny|miss].
    + apply Nat.ltb_lt in tiny. nia.
    + apply negb_true_iff, Nat.eqb_neq in miss.
      exfalso. apply miss. apply Nat.Lcm0.mod_divide. exists b. nia.
  - intro pr. unfold heardOn. destruct (prime n) eqn:e; [reflexivity|].
    destruct (proper n (proj1 pr) e) as [d [lo [hi div]]].
    destruct (only_one n d pr div); lia.
Qed.

Lemma prime_factor n : 2<=n -> exists p, indivisible p /\ Nat.divide p n.
Proof.
  induction n using lt_wf_ind. intro big. destruct (prime n) eqn:e.
  - exists n. split; [exact (proj1 (bridge_law _) e)|apply Nat.divide_refl].
  - destruct (proper _ big e) as [d [lo [hi div]]].
    destruct (H d hi lo) as [p [pr inside]]. exists p.
    split; [assumption|exact (Nat.divide_trans _ _ _ inside div)].
Qed.

Lemma small_test n : 2<=n -> prime n=false ->
    exists p, indivisible p /\ p*p<=n /\ Nat.divide p n.
Proof.
  intros big miss. destruct (proper _ big miss) as [d [lo [hi [k eq]]]].
  assert (two : 2<=Nat.min k d) by (apply Nat.min_glb;nia).
  destruct (prime_factor _ two) as [p [pr div]].
  pose proof (Nat.divide_pos_le p (Nat.min k d) ltac:(lia) div) as size.
  exists p. split; [assumption|]. split.
  - assert (pk : p<=k) by lia. assert (pd : p<=d) by lia. nia.
  - apply (Nat.divide_trans _ _ _ div).
    destruct (Nat.le_ge_cases k d) as [le|ge].
    + rewrite Nat.min_l by assumption. exists d. nia.
    + rewrite Nat.min_r by assumption. exists k. nia.
Qed.

Theorem prime_law : PrimeLaw.
Proof.
  intro n. split.
  - intro pr. split; [exact (proj1 pr)|].
    intros p hp fits div. destruct hp as [large part]. unfold leN,square in fits.
    destruct (only_one n p pr div); nia.
  - intros [big ok]. apply (proj1 (bridge_law _)).
    unfold heardOn. destruct (prime n) eqn:e; [reflexivity|].
    destruct (small_test n big e) as [p [pr [fit div]]]. exfalso. exact (ok p pr fit div).
Qed.

Lemma prime_square_divisor p d :
    indivisible p -> indivisible d -> Nat.divide d (p*p) -> d=p.
Proof.
  intros hp hd div.
  assert (both : Nat.divide d p).
  { destruct (only_one d _ hd (Nat.gcd_divide_l d p)) as [one|all].
    - exact (Nat.gauss d p p div one).
    - rewrite <- all at 1. apply Nat.gcd_divide_r. }
  destruct (only_one p d hp both); [pose proof (proj1 hd); lia|assumption].
Qed.

Theorem square_law : SquareLaw.
Proof.
  intro n. split.
  - intros [[big pass] fail]. destruct (prime n) eqn:e.
    + exfalso. apply fail. exact (proj1 (prime_law _) (proj1 (bridge_law _) e)).
    + destruct (small_test n big e) as [p [pr [fit div]]].
      exists p. split; [assumption|]. unfold eqN,square.
      destruct (Nat.lt_ge_cases (p*p) n) as [lt|ge]; [exfalso;exact (pass p pr lt div)|lia].
  - intros [p [pr sq]]. unfold eqN,square in sq. subst n.
    split.
    + split; [unfold leN; pose proof (proj1 pr); nia|].
      intros d hd small div. unfold ltN,square in small.
      pose proof (prime_square_divisor _ _ pr hd div). nia.
    + intros [_ check]. apply (check p pr (Nat.le_refl _)). exists p. reflexivity.
Qed.

Theorem trap_law : TrapLaw.
Proof.
  apply (proj2 (square_law 49)). exists 7. split; [apply (proj1 (bridge_law _))|]; reflexivity.
Qed.

Lemma tally_step f i : tally f (i+1) = tally f i + if f i then 1 else 0.
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma ordered f i j : i<=j -> tally f i <= tally f j.
Proof.
  intro le. induction le as [|j le ih]; [lia|].
  change (tally f i <= tally f j + if f j then 1 else 0). lia.
Qed.

Lemma reaches f s t rank : tally f s < rank -> rank <= tally f t ->
  exists x, s<=x /\ x<t /\ tally f (S x)=rank.
Proof.
  induction t as [|t ih].
  - intros h e. change (rank<=0) in e. lia.
  - intros h e. destruct (Nat.le_gt_cases rank (tally f t)) as [before|new].
    + destruct (ih h before) as [x [le [lt hit]]]. exists x. lia.
    + assert (l : s<=t).
      { destruct (Nat.le_gt_cases s t) as [l | over]; [assumption|].
        pose proof (ordered f _ _ over). lia. }
      exists t. assert (tally f (S t) = tally f t + if f t then 1 else 0) by reflexivity.
      destruct (f t); lia.
Qed.

Lemma shift f s w x :
    triple f s w -> s<=x -> x<=s+2*w ->
    tally f (x+w)=tally f x+hits f s w.
Proof.
  intros rep lo. induction lo as [|x le ih].
  - intros _. unfold hits. pose proof (ordered f s (s+w) ltac:(lia)). lia.
  - intro hi. specialize (ih ltac:(lia)).
    specialize (rep x le ltac:(lia)).
    rewrite Nat.add_succ_l. cbn [tally]. rewrite rep. lia.
Qed.

Lemma local_rank k d : 0<d -> d<6 ->
  prime k=true -> prime (k+d)=true -> prime (k+d+d)=true -> k=3.
Proof.
  intros pos small p q r.
  assert (limit : forall i, prime i=true ->
     2<=i /\ (i mod 2=0 -> i=2) /\ (i mod 3=0 -> i=3)).
  { intros i b. pose proof (proj1 (bridge_law i) b) as good.
    split; [exact (proj1 good)|]. split; intro eq;
      apply Nat.Lcm0.mod_divide in eq; destruct (only_one _ _ good eq); lia. }
  destruct (limit _ p) as [a [x u]].
  destruct (limit _ q) as [b [y v]].
  destruct (limit _ r) as [c [z w]].
  assert (middle : (k+d) mod 2=1).
  { pose proof (Nat.mod_upper_bound (k+d) 2 ltac:(lia)). lia. }
  assert (even : d=2 \/ d=4).
  { rewrite Nat.Div0.add_mod, middle in z.
    assert (d=1 \/ d=2 \/ d=3 \/ d=4 \/ d=5) by lia.
    destruct H as [-> | [-> | [-> | [-> | ->]]]]; first [lia|specialize (z eq_refl);lia]. }
  pose proof (Nat.mod_upper_bound k 3 ltac:(lia)).
  assert (cases : k mod 3=0 \/ k mod 3=1 \/ k mod 3=2) by lia.
  replace (k+d+d) with (k+(d+d)) in w by lia.
  rewrite Nat.Div0.add_mod in v. rewrite Nat.Div0.add_mod in w.
  destruct even as [->| ->], cases as [eq|[eq|eq]];
    rewrite eq in v,w; first [exact (u eq)|specialize (v eq_refl);lia|specialize (w eq_refl);lia].
Qed.

Lemma hit_rank f s w : triple f s w -> triple (high f) s w ->
    0 < hits f s w -> hits f s w < 6 ->
    forall x, s<=x -> x<s+w -> high f x=true -> tally f (S x)=3.
Proof.
  intros first second pos small x l h hit.
  pose proof (second x l ltac:(lia)) as p.
  pose proof (second (x+w) ltac:(lia) ltac:(lia)) as q.
  rewrite p,hit in q. rewrite hit in p. unfold high in *.
  rewrite <- Nat.add_succ_l, (shift f s w (S x) first ltac:(lia) ltac:(lia)) in p.
  rewrite <- Nat.add_succ_l, (shift f s w (S (x+w)) first ltac:(lia) ltac:(lia)),
          <- Nat.add_succ_l, (shift f s w (S x) first ltac:(lia) ltac:(lia)) in q.
  exact (local_rank _ _ pos small hit p q).
Qed.

Lemma exception s w : lightPair s w -> s=5 /\ w=6.
Proof.
  intros [first [second [[a [al [ah ab]]] [[b [bl [bh bb]]] small]]]].
  assert (pos : 0<hits prime s w).
  { pose proof (ordered prime s a al) as l.
    pose proof (ordered prime (S a) (s+w) ah) as h.
    change (tally prime a + (if prime a then 1 else 0) <= tally prime (s+w)) in h.
    rewrite ab in h. unfold hits. lia. }
  pose proof (hit_rank prime s w first second pos small) as only.
  pose proof (only b bl bh bb) as heard3.
  pose proof (ordered prime s (S b) ltac:(lia)) as lo.
  pose proof (ordered prime (S b) (s+w) bh) as hi.
  assert (prior : 2<=tally prime s).
  { destruct (Nat.le_gt_cases 2 (tally prime s)); [assumption|].
    destruct (reaches prime s (s+w) 2 ltac:(lia) ltac:(lia)) as [x [l [h e]]].
    assert (yes : high prime x=true) by (unfold high;rewrite e;reflexivity).
    pose proof (only x l h yes). lia. }
  assert (finish : tally prime (s+w)<5).
  { destruct (Nat.lt_ge_cases (tally prime (s+w)) 5); [assumption|].
    destruct (reaches prime s (s+w) 5 ltac:(lia) ltac:(lia)) as [x [l [h e]]].
    assert (yes : high prime x=true) by (unfold high;rewrite e;reflexivity).
    pose proof (only x l h yes). lia. }
  assert (new : tally prime (s+w) = tally prime s + hits prime s w)
    by (unfold hits;lia).
  assert (p : prime (tally prime (S b)+hits prime s w)=true).
  { pose proof (second b bl ltac:(lia)) as e. rewrite bb in e. unfold high in e.
    rewrite <- Nat.add_succ_l, (shift _ _ _ (S b) first ltac:(lia) ltac:(lia)) in e. exact e. }
  assert (not1 : hits prime s w <> 1).
  { intro one. rewrite one,heard3 in p. discriminate. }
  assert (begin_count : tally prime s=2) by lia.
  assert (end_count : tally prime (s+w)=4) by lia.
  assert (starts : prime s=true).
  { destruct (prime s) eqn:atS; [reflexivity|].
    assert (rank : tally prime (S s)=2).
    { cbn [tally]. rewrite begin_count,atS. reflexivity. }
    assert (yes : high prime s=true) by (unfold high;rewrite rank;reflexivity).
    pose proof (only s ltac:(lia) ltac:(lia) yes). lia. }
  assert (next : prime (s+w)=true) by (rewrite (first s ltac:(lia) ltac:(lia));assumption).
  assert (bounded : s+w<13).
  { destruct (Nat.lt_ge_cases (s+w) 13); [assumption|].
    pose proof (ordered prime 13 (s+w) H).
    assert (tally prime 13=5) by reflexivity. lia. }
  assert (rank3 : tally prime (S s)=3).
  { cbn [tally]. rewrite begin_count,starts. reflexivity. }
  assert (rank5 : tally prime (S (s+w))=5).
  { cbn [tally]. rewrite end_count,next. reflexivity. }
  assert (startAt : s=5).
  { assert (table : forallb (fun n =>
       negb (prime n && (tally prime (S n) =? 3)) || (n =? 5)) (seq 0 13)=true)
       by reflexivity.
    rewrite forallb_forall in table. specialize (table s ltac:(apply in_seq;lia)).
    rewrite starts,rank3 in table. exact (proj1 (Nat.eqb_eq s 5) table). }
  assert (nextAt : s+w=11).
  { assert (table : forallb (fun n =>
       negb (prime n && (tally prime (S n) =? 5)) || (n =? 11)) (seq 0 13)=true)
       by reflexivity.
    rewrite forallb_forall in table. specialize (table (s+w) ltac:(apply in_seq;lia)).
    rewrite next,rank5 in table. exact (proj1 (Nat.eqb_eq _ _) table). }
  lia.
Qed.

Theorem light_law : LightLaw.
Proof.
  intros s w. split; [apply exception|]. intros [a b]. unfold eqN in *. subst s w.
  assert (table : forallb (fun x =>
    (Bool.eqb (prime (x+6)) (prime x) && Bool.eqb (high prime (x+6)) (high prime x)))
    (seq 5 12)=true) by reflexivity.
  rewrite forallb_forall in table.
  unfold lightPair. split.
  - intros x l h. specialize (table x ltac:(apply in_seq;lia)).
    exact (proj1 (Bool.eqb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) table))).
  - split.
    + intros x l h. specialize (table x ltac:(apply in_seq;lia)).
      exact (proj1 (Bool.eqb_true_iff _ _) (proj2 (proj1 (andb_true_iff _ _) table))).
    + split; [exists 5; repeat split; try lia; reflexivity|].
      split; [exists 5; repeat split; try lia; reflexivity|vm_compute; lia].
Qed.

Theorem rank_law : RankLaw.
Proof.
  intro x. exact (iff_trans (bridge_law _) (prime_law _)).
Qed.

Theorem plateau_law : PlateauLaw.
Proof.
  assert (t : forallb (fun n => rankAt (rankAt n) =? band n) (seq 5 18)=true)
    by reflexivity.
  intros x lo hi. unfold leN in lo. unfold ltN in hi.
  rewrite forallb_forall in t. specialize (t x ltac:(apply in_seq;lia)).
  exact (proj1 (Nat.eqb_eq _ _) t).
Qed.

Theorem filter_law : FilterLaw.
Proof.
  intros f s w ok. destruct (proj1 (light_law _ _) ok) as [hs hw].
  unfold eqN in hs, hw. subst s w. split.
  - intros [[x [l [h hit]]] same].
    assert (b : rankAt (rankAt x)=2).
    { pose proof (plateau_law x l ltac:(unfold ltN;lia)) as eq.
      unfold eqN in eq. rewrite eq. unfold band.
      replace ((x-5)/6) with 0 by (symmetry;apply Nat.div_small;lia). reflexivity. }
    unfold last in hit. rewrite b in hit.
    assert (a : last f 11) by (apply (proj2 (same 5 ltac:(lia) ltac:(lia)));exact hit).
    assert (c : last f 17) by (apply (proj2 (same 11 ltac:(lia) ltac:(lia)));exact a).
    exact (conj hit (conj a c)).
  - intros [h2 [h3 h4]].
    assert (all : forall x, 5<=x -> x<23 -> last f x).
    { intros x l h. unfold last. pose proof (plateau_law x l h) as eq.
      unfold eqN in eq. rewrite eq.
      assert (floor : (x-5)/6<3) by (apply Nat.Div0.div_lt_upper_bound;lia).
      assert (cases : band x=2 \/ band x=3 \/ band x=4) by (unfold band;lia).
      destruct cases as [-> | [-> | ->]]; assumption. }
    split.
    + exists 5. split; [lia|]. split; [lia|exact h2].
    + intros x l h. split; intros _;apply all;lia.
Qed.

Lemma at_four : strictCut 4 /\ ~closed 4.
Proof.
  apply (proj2 (square_law 4)). exists 2.
  split; [apply (proj1 (bridge_law _))|]; reflexivity.
Qed.

Lemma smaller i : heardOn i -> strictCut i.
Proof.
  intro h. destruct (proj1 (prime_law i) (proj1 (bridge_law i) h)) as [lo test].
  split; [exact lo|]. intros p good fit.
  apply (test p good); unfold leN,ltN in *; lia.
Qed.

Theorem false_law : FalseLaw.
Proof.
  assert (ok : lightPair 5 6) by (apply (proj2 (light_law _ _)); split;reflexivity).
  split; [assumption|]. split.
  - intro rep. exact (proj2 at_four (proj2 (proj2 (proj1 (filter_law _ _ _ ok) rep)))).
  - apply (proj2 (filter_law _ _ _ ok)). split; [apply smaller;reflexivity|].
    split; [apply smaller;reflexivity|exact (proj1 at_four)].
Qed.

Theorem at_law : AtLaw.
Proof. split; [reflexivity|]. split; [reflexivity|].
  split; [intro h; discriminate h|exact (proj1 at_four)].
Qed.
