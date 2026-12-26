From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems Shortest Withheld.

Definition Agrees : nat -> nat -> Menu -> Menu -> Prop :=
fun t m d e => allN (fun i => allN (fun x => implies (ltN i m)
  (implies (ltN x t) (eqB (d i x) (e i x)))))
.

Definition Attains : nat -> nat -> nat -> Menu -> nat -> Prop :=
fun t h m d k => someMenu (fun e =>
  both (Agrees t m d e) (Cost (addN t h) m e k))
.

Definition CouldMatch : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => someMenu (fun e =>
  both (Agrees t m d e) (Whole (addN t h) m e))
.

Definition Survivors : nat -> nat -> nat -> Menu -> Prop :=
fun t a z d => allN (fun i => allN (fun x => implies (leN a i)
  (implies (ltN i (addN a z)) (implies (ltN x t) (eqB (d i x) off)))))
.

Definition Ceiling : nat -> nat -> nat -> nat :=
fun u h z => addN u (least h z)
.

Definition Worst : nat -> nat -> nat -> Menu -> Menu :=
fun t h a d i x => selectBit (before x t) (d i x)
  (andB (notB (before i a)) (sameN x (addN t (least (subtract i a) (minusOne h)))))
.

Definition Combine : nat -> View -> View -> View :=
fun u w f b => choose (before b u) (w b) (f (subtract b u))
.

Definition Contains : nat -> nat -> nat -> View -> Prop :=
fun t s k w => allN (fun j => implies (ltN j s)
  (someN (fun b => both (ltN b k) (eqN (w b) (addN t j)))))
.

Definition Indexing : nat -> View -> View -> Prop :=
fun m f g => allN (fun i => implies (ltN i m)
  (both (ltN (f i) m) (both (ltN (g i) m)
    (both (eqN (g (f i)) i) (eqN (f (g i)) i)))))
.

Definition Pull : View -> Menu -> Menu :=
fun f d i x => d (f i) x
.

Definition Report : nat -> nat -> Menu -> nat -> nat -> Prop :=
fun t m d u z => allN (fun h => implies (ltN zero h)
  (both (iffP (CouldMatch t h m d) (ltN zero z))
    (allN (fun k => iffP (Attains t h m d k)
      (both (ltN zero k) (leN k (Ceiling u h z)))))))
.

Definition ReduceLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun s =>
  allN (fun k => allMap (fun w => implies (Cost t m d u)
    (implies (Exposes t m k d w) (implies (Contains t s k w) (leN (addN u s) k))))))))))
.

Definition UpperLaw : Prop :=
allN (fun t => allN (fun h => allN (fun a => allN (fun z => allMenu (fun d =>
  allN (fun u => allMenu (fun e => allN (fun k =>
    implies (Cost t a d u) (implies (Survivors t a z d) (implies (Agrees t (addN a z) d e)
      (implies (Cost (addN t h) (addN a z) e k) (leN k (Ceiling u h z)))))))))))))
.

Definition WorstLaw : Prop :=
allN (fun t => allN (fun h => allN (fun a => allN (fun z => allMenu (fun d => allN (fun u =>
  implies (ltN zero h) (implies (Cost t a d u) (implies (Survivors t a z d)
    (both (Agrees t (addN a z) d (Worst t h a d))
      (Cost (addN t h) (addN a z) (Worst t h a d) (Ceiling u h z)))))))))))
.

Definition MatchLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  iffP (CouldMatch t h m d) (Whole t m d)))))
.

Definition TailLaw : Prop :=
allN (fun t => allN (fun a => allN (fun z => allMenu (fun d => allN (fun u =>
  implies (Cost t a d u) (implies (Survivors t a z d)
    (iffP (Whole t (addN a z) d) (ltN zero z))))))))
.

Definition RangeLaw : Prop :=
allN (fun t => allN (fun a => allN (fun z => allMenu (fun d => allN (fun u =>
  implies (ltN zero (addN a z)) (implies (Cost t a d u) (implies (Survivors t a z d)
    (Report t (addN a z) d u z))))))))
.

Definition ReorderLaw : Prop :=
allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allMenu (fun d => allN (fun k =>
  implies (Indexing m f g) (iffP (Cost t m (Pull f d) k) (Cost t m d k))))))))
.

Definition MenuLaw : Prop :=
allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allMenu (fun d => allN (fun u =>
  allN (fun z => implies (Indexing m f g)
    (iffP (Report t m (Pull f d) u z) (Report t m d u z)))))))))
.

Definition IssueLaw : Prop :=
allN (fun t => allN (fun a => allN (fun z => allMap (fun f => allMap (fun g =>
  allMenu (fun d => allN (fun u => implies (ltN zero (addN a z))
    (implies (Indexing (addN a z) f g) (implies (Cost t a (Pull f d) u)
      (implies (Survivors t a z (Pull f d)) (Report t (addN a z) d u z)))))))))))
.

Definition StopLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun z =>
  allN (fun h => allN (fun j => allN (fun k => implies (Report t m d u z)
    (implies (ltN zero h) (implies (ltN zero j) (implies (leN z h) (implies (leN z j)
      (iffP (Attains t h m d k) (Attains t j m d k))))))))))))))
.

Definition GrowLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun z =>
  allN (fun h => implies (Report t m d u z) (implies (ltN zero h) (implies (ltN h z)
    (both (Attains t (successor h) m d (successor (Ceiling u h z)))
      (deny (Attains t h m d (successor (Ceiling u h z)))))))))))))
.

Definition NoHiddenLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u =>
  iffP (Attains t zero m d u) (Cost t m d u)))))
.

Definition EmptyLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d =>
  both (deny (CouldMatch t h zero d)) (allN (fun k => iffP (Attains t h zero d k) (eqN k zero))))))
.

Lemma drop_slot k b j (w : View) (hb : b<S k) (hj : j<S k) (ne : j<>b) :
    exists c,c<k /\ Delete k w b c=w j.
Proof.
  destruct (omit_one k b j hj hb ne) as [c [hc e]].
  exists c. split;[assumption|]. unfold Delete. now rewrite e.
Qed.

Theorem reduce_law : ReduceLaw.
Proof.
  intros t m d u s. induction s as [|s ih];intros k w price hit tail.
  - destruct price as [_ [_ lim]]. unfold addN. rewrite Nat.add_0_r. exact (lim k w hit).
  - destruct (tail s (Nat.lt_succ_diag_r _)) as [b [hb e]].
    change (w b=t+s) in e. unfold ltN in hb.
    destruct k as [|k];[lia|].
    assert (v : Exposes t m k d (Delete k w b)).
    { intros i hi. destruct (hit i hi) as [j [hj [lt x]]].
      unfold ltN in lt. destruct (drop_slot k b j w hb hj ltac:(intro;subst;lia)) as [c [hc a]].
      exists c. split;[exact hc|]. now rewrite a. }
    assert (p : Contains t s k (Delete k w b)).
    { intros j hj. unfold ltN in hj.
      destruct (tail j ltac:(unfold ltN;lia)) as [l [hl q]].
      unfold eqN,addN in q.
      destruct (drop_slot k b l w hb hl ltac:(intro;subst;lia)) as [c [hc a]].
      exists c. exact (conj hc (eq_trans a q)). }
    specialize (ih k _ price v p). unfold leN,addN in *. lia.
Qed.

Lemma combine_left u w f b (h : b<u) : Combine u w f b=w b.
Proof. unfold Combine,choose,before. now rewrite (proj2 (Nat.ltb_lt _ _) h). Qed.

Lemma combine_right u w f b : Combine u w f (u+b)=f b.
Proof.
  unfold Combine,choose,before,subtract.
  destruct (Nat.ltb_spec0 (u+b) u);[lia|]. f_equal. lia.
Qed.

Lemma hidden_hits t h a z d e (s : Survivors t a z d) (same : Agrees t (a+z) d e)
    (dirty : Dirty (t+h) (a+z) e) :
    exists f : View,forall j,j<z -> t<=f j /\ f j<t+h /\ Miss e (a+j) (f j).
Proof.
  apply (finite_choices z (fun j x => t<=x /\ x<t+h /\ Miss e (a+j) x)).
  intros j hj. assert (u : a+j<a+z) by lia.
  destruct (dirty _ u) as [x [hx v]]. exists x. split;[|exact (conj hx v)].
  destruct (le_lt_dec t x) as [p|p];[exact p|].
  pose proof (s (a+j) x ltac:(unfold leN;lia) u p) as f. rewrite (same _ _ u p) in f.
  unfold Miss,eqB,lit in v. unfold eqB,off in f. congruence.
Qed.

Theorem upper_law : UpperLaw.
Proof.
  intros t h a z d u e k pu ok same pk.
  pose proof (proj1 (whole_law _ _ _) (no_quote _ _ _ _ pk)) as dirty.
  destruct (hidden_hits t h a z d e ok same dirty) as [f valid].
  destruct pu as [w [cert _]]. destruct pk as [_ [_ lim]].
  set (v:=fun b => if h<=?z then t+b else f b).
  apply (lim (u+Nat.min h z) (Combine u w v)).
  intros i hi. change (i<a+z) in hi. destruct (lt_dec i a) as [b|b].
  - destruct (cert _ b) as [j [hj [ht p]]]. unfold ltN in hj,ht.
    exists j. split;[unfold ltN;lia|]. rewrite combine_left by exact hj.
    split;[unfold ltN,addN;lia|]. exact (eq_trans (eq_sym (same _ _ hi ht)) p).
  - assert (jz : i-a<z) by lia.
    destruct (valid _ jz) as [l [r v0]]. replace (a+(i-a)) with i in v0 by lia.
    destruct (Nat.leb_spec0 h z) as [x|x].
    + exists (u+(f (i-a)-t)). split;[unfold ltN;lia|]. rewrite combine_right.
      unfold v. replace (t+(f (i-a)-t)) with (f (i-a)) by lia.
      exact (conj r v0).
    + exists (u+(i-a)). split;[unfold ltN;lia|]. rewrite combine_right.
      unfold v. exact (conj r v0).
Qed.

Lemma worst_in t h a d i x (hx : x<t) : Worst t h a d i x=d i x.
Proof. unfold Worst,selectBit,before. now rewrite (proj2 (Nat.ltb_lt _ _) hx). Qed.

Lemma worst_first t h a d i x (hi : i<a) (hx : t<=x) : Worst t h a d i x=false.
Proof.
  unfold Worst,selectBit,before,andB,notB.
  now rewrite (proj2 (Nat.ltb_ge _ _) hx),(proj2 (Nat.ltb_lt _ _) hi).
Qed.

Lemma worst_late t h a d i x (hi : a<=i) (hx : t<=x) :
    Miss (Worst t h a d) i x <-> x=t+Nat.min (i-a) (h-1).
Proof.
  unfold Miss,eqB,lit,Worst,selectBit,before,andB,notB,sameN,addN,least,minusOne,subtract,one.
  rewrite (proj2 (Nat.ltb_ge _ _) hx),(proj2 (Nat.ltb_ge _ _) hi).
  cbn [negb andb]. apply Nat.eqb_eq.
Qed.

Theorem worst_law : WorstLaw.
Proof.
  intros t h a z d u hh c fixed. change (0<h) in hh.
  assert (same : Agrees t (a+z) d (Worst t h a d)).
  { intros i x _ hx. exact (eq_sym (worst_in t h a d i x hx)). }
  split;[exact same|].
  assert (dirty : Dirty (t+h) (a+z) (Worst t h a d)).
  { intros i hi. destruct (lt_dec i a) as [q|q].
    - destruct (proj1 (whole_law _ _ _) (no_quote _ _ _ _ c) i q) as [x [hx v]].
      exists x. split;[unfold ltN in *;lia|].
      exact (eq_trans (worst_in t h a d i x hx) v).
    - exists (t+Nat.min (i-a) (h-1)). split;[unfold ltN;lia|].
      apply (proj2 (worst_late t h a d i (t+Nat.min (i-a) (h-1)) ltac:(lia) ltac:(lia))). reflexivity. }
  destruct (proj1 (find_law _ _ _) (proj2 (whole_law _ _ _) dirty)) as [k v].
  pose proof (upper_law t h a z d u _ k c fixed same v) as bound.
  assert (p : Ceiling u h z<=k).
  { destruct v as [w [e _]]. apply (reduce_law t a d u (Nat.min h z) k w c).
    - intros i hi. unfold ltN in hi.
      destruct (e i ltac:(unfold ltN;lia)) as [b [hb [_ x]]].
      assert (l : w b<t).
      { destruct (lt_dec (w b) t);[assumption|].
        unfold Miss,eqB in x. rewrite worst_first in x by lia. discriminate. }
      exists b. split;[assumption|]. split;[assumption|].
      exact (eq_trans (eq_sym (worst_in _ _ _ _ _ _ l)) x).
    - intros j hj. unfold ltN in hj. assert (hi : a+j<a+z) by lia.
      destruct (e _ hi) as [b [hb [_ val]]].
      assert (l : t<=w b).
      { destruct (le_lt_dec t (w b)) as [x|x];[exact x|].
        pose proof (fixed (a+j) (w b) ltac:(unfold leN;lia) hi x) as zeroed.
        unfold Miss,eqB,lit in val. rewrite worst_in in val by assumption.
        unfold eqB,off in zeroed. congruence. }
      apply (proj1 (worst_late t h a d (a+j) _ ltac:(lia) l)) in val.
      exists b. split;[assumption|]. unfold eqN,addN. lia. }
  assert (eq : k=Ceiling u h z) by (unfold leN in bound;lia).
  rewrite <- eq. exact v.
Qed.

Theorem match_law : MatchLaw.
Proof.
  intros t h m d. split.
  - intros [e [s [i [hi v]]]]. exists i. split;[exact hi|].
    intros x hx. unfold ltN in hx.
    exact (eq_trans (s i x hi hx) (v x ltac:(unfold ltN,addN;lia))).
  - intros [i [hi v]]. exists (fun j x=>if x <? t then d j x else false). split.
    + intros j x _ hx. now rewrite (proj2 (Nat.ltb_lt _ _) hx).
    + exists i. split;[assumption|]. intros x _.
      destruct (Nat.ltb_spec0 x t) as [l|l];[exact (v x l)|reflexivity].
Qed.

Theorem tail_law : TailLaw.
Proof.
  intros t a z d u c s. split.
  - intros [i [hi h]]. change (i<a+z) in hi.
    destruct (lt_dec i a) as [q|q].
    + exfalso. apply (no_quote _ _ _ _ c). exists i. exact (conj q h).
    + unfold ltN,zero. lia.
  - intro b. change (0<z) in b. exists a. split;[unfold ltN,addN;lia|].
    intros x hx. exact (s a x (Nat.le_refl _) ltac:(unfold ltN,addN;lia) hx).
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros t a z d u pos c s h hh. split.
  - exact (iff_trans (match_law _ _ _ _) (tail_law _ _ _ _ _ c s)).
  - intro k. split.
    + intros [e [same price]]. split;[exact (price_pos _ _ _ _ pos price)|].
      exact (upper_law _ _ _ _ _ _ _ _ c s same price).
    + intros [p le]. destruct (worst_law t h a z d u hh c s) as [same maximal].
      assert (gt : t<t+h) by (change (0<h) in hh;lia).
      destruct (fill_law (t+h) (a+z) t _ _ _ gt maximal p le) as [b [_ x]].
      exists (Raise t (Worst t h a d) b). split;[|exact x].
      intros i j hi hj. unfold ltN in hj. unfold eqB.
      rewrite away by lia. exact (same i j hi hj).
Qed.

Lemma back m f g (p : Indexing m f g) : Indexing m g f.
Proof.
  intros i hi. destruct (p _ hi) as [u [v [q r]]].
  exact (conj v (conj u (conj r q))).
Qed.

Lemma reindexed t m k d f g w (a : Indexing m f g) :
    Exposes t m k (Pull f d) w <-> Exposes t m k d w.
Proof.
  split.
  - intros ex i hi. destruct (a i hi) as [_ [v [_ r]]].
    destruct (ex _ v) as [j [hj [y b]]].
    unfold Miss,eqB,Pull in b. rewrite r in b. exists j. exact (conj hj (conj y b)).
  - intros ex i hi. destruct (ex _ (proj1 (a i hi))) as [j [hj [y b]]].
    exists j. exact (conj hj (conj y b)).
Qed.

Theorem reorder_law : ReorderLaw.
Proof.
  intros t m f g d k a. split.
  - intros [w [v q]]. exists w. split;[exact (proj1 (reindexed _ _ _ _ _ _ _ a) v)|].
    intros r x e. exact (q r x (proj2 (reindexed _ _ _ _ _ _ _ a) e)).
  - intros [w [v q]]. exists w. split;[exact (proj2 (reindexed _ _ _ _ _ _ _ a) v)|].
    intros r x e. exact (q r x (proj1 (reindexed _ _ _ _ _ _ _ a) e)).
Qed.

Lemma revive t h m d k f g (a : Indexing m f g) :
    Attains t h m (Pull f d) k <-> Attains t h m d k.
Proof.
  split.
  - intros [e [b q]]. exists (Pull g e). split.
    + intros i x hi hx. destruct (a i hi) as [_ [v [_ eq]]].
      pose proof (b _ _ v hx) as u. unfold eqB,Pull in u. rewrite eq in u. exact u.
    + exact (proj2 (reorder_law _ _ _ _ _ _ (back _ _ _ a)) q).
  - intros [e [b q]]. exists (Pull f e). split.
    + intros i x hi hx. exact (b _ _ (proj1 (a i hi)) hx).
    + exact (proj2 (reorder_law _ _ _ _ _ _ a) q).
Qed.

Lemma match_reordered t h m d f g (a : Indexing m f g) :
    CouldMatch t h m (Pull f d) <-> CouldMatch t h m d.
Proof.
  rewrite (match_law t h m (Pull f d)),(match_law t h m d). split.
  - intros [i [hi v]]. exists (f i). exact (conj (proj1 (a _ hi)) v).
  - intros [i [hi v]]. destruct (a _ hi) as [_ [q [_ e]]].
    exists (g i). split;[exact q|]. intros x hx. unfold eqB,Pull. rewrite e. exact (v _ hx).
Qed.

Theorem menu_law : MenuLaw.
Proof.
  intros t m f g d u z a. split;intros r h hh;destruct (r h hh) as [x y].
  - split;[exact (iff_trans (iff_sym (match_reordered t h m d f g a)) x)|].
    intro k. exact (iff_trans (iff_sym (revive t h m d k f g a)) (y k)).
  - split;[exact (iff_trans (match_reordered t h m d f g a) x)|].
    intro k. exact (iff_trans (revive t h m d k f g a) (y k)).
Qed.

Theorem issue_law : IssueLaw.
Proof.
  intros t a z f g d u p orders c s.
  exact (proj1 (menu_law t _ _ _ d u z orders) (range_law t a z (Pull f d) u p c s)).
Qed.

Theorem stop_law : StopLaw.
Proof.
  intros t m d u z h j k r a b l w.
  pose proof (proj2 (r h a) k) as p. pose proof (proj2 (r j b) k) as q.
  unfold Ceiling,least in p,q. unfold leN in l,w.
  rewrite Nat.min_r in p by assumption. rewrite Nat.min_r in q by assumption.
  exact (iff_trans p (iff_sym q)).
Qed.

Theorem grow_law : GrowLaw.
Proof.
  intros t m d u z h r a b. unfold ltN in b. split.
  - apply (proj2 (proj2 (r (S h) ltac:(unfold ltN,zero;lia)) _)).
    unfold both,Ceiling,addN,least,successor,leN,zero,ltN. lia.
  - intro e. pose proof (proj2 (proj1 (proj2 (r h a) _) e)) as x.
    unfold Ceiling,least,addN,leN,successor in x. lia.
Qed.

Theorem no_hidden_law : NoHiddenLaw.
Proof.
  intros t m d u. split.
  - intros [e [s v]]. unfold addN,zero in v. rewrite Nat.add_0_r in v.
    refine (equal_cost _ _ _ _ _ _ _ v).
    + intros i x hi hx b. exact (eq_trans (s _ _ hi hx) b).
    + intros i x hi hx b. exact (eq_trans (eq_sym (s _ _ hi hx)) b).
  - intro p. exists d. split;[intros i x _ _;reflexivity|].
    unfold addN,zero. rewrite Nat.add_0_r. assumption.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros t h d. split.
  - intros [e [_ [i [hi _]]]]. unfold ltN,zero in hi. lia.
  - intro k. split.
    + intros [e [_ c]]. exact (proj2 (proj2 (proj2 (bound_law _ _ _ _ c))) eq_refl).
    + intro q. unfold eqN,zero in q. subst k. exists d. split;[intros i x _ _;reflexivity|].
      apply Withheld.empty_law.
Qed.
