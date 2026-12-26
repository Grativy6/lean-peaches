From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems Shortest Withheld Redactions KeepQuotes.

Definition Delta : nat -> Menu -> View -> View -> nat -> Menu :=
fun t d g f i j x => selectBit (before x t)
  (andB (notB (d i x)) (d (f j) x)) (notB (sameN (g i) (g (f j))))
.

Definition Collapse : nat -> View -> View :=
fun t w a => least (w a) t
.

Definition Lift : nat -> Menu -> nat -> View -> View :=
fun t d i w a => Probe t d i (w a)
.

Definition Lost : nat -> nat -> nat -> Menu -> View -> nat -> View -> nat -> nat -> Prop :=
fun t h m d g r f k i => someMenu (fun e => someMap (fun w =>
  both (InScope t h m d g e)
    (both (FitsView (addN t h) k e w i)
      (deny (Has (addN t h) r k (Pull f e) w)))))
.

Definition Fails : nat -> nat -> nat -> Menu -> View -> nat -> View -> nat -> Prop :=
fun t h m d g r f k => someN (fun i => both (ltN i m) (Lost t h m d g r f k i))
.

Definition Within : nat -> nat -> nat -> Menu -> View -> nat -> View -> nat -> Prop :=
fun t h m d g r f k => allMenu (fun e => implies (InScope t h m d g e)
  (allN (fun q => implies (leN q k) (allMap (fun w =>
    iffP (Has (addN t h) m q e w) (Has (addN t h) r q (Pull f e) w))))))
.

Definition Earliest : nat -> nat -> nat -> Menu -> View -> nat -> View -> nat -> Prop :=
fun t h m d g r f k => both (Fails t h m d g r f k)
  (allN (fun q => implies (Fails t h m d g r f q) (leN k q)))
.

Definition AtLeast : nat -> Menu -> View -> nat -> View -> nat -> nat -> Prop :=
fun t d g r f k i => either (Whole (successor t) r (Delta t d g f i))
  (someN (fun q => both (Cost (successor t) r (Delta t d g f i) q) (leN k q)))
.

Definition Chart : nat -> nat -> Menu -> View -> nat -> View -> nat -> Prop :=
fun t m d g r f k =>
  both (someN (fun i => both (ltN i m) (Cost (successor t) r (Delta t d g f i) k)))
    (allN (fun i => implies (ltN i m) (AtLeast t d g r f k i)))
.

Definition Prefix : View :=
fun j => j
.

Definition Demo : nat -> Menu :=
fun q i x => andB (before i q) (sameN x i)
.

Definition Tags : nat -> nat -> View :=
fun q r i => choose (orB (before i q) (sameN i r)) zero one
.

Definition CompressLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => allN (fun i => allMenu (fun e => allMap (fun w =>
    implies (Fits r m f) (implies (ltN i m) (implies (InScope t h m d g e)
      (implies (FitsView (addN t h) k e w i)
        (implies (Exposes (addN t h) r k (Pull f e) w)
          (Exposes (successor t) r k (Delta t d g f i) (Collapse t w)))))))))))))))))
.

Definition RealizeLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => allN (fun i => allMap (fun w =>
    implies (ltN zero h)
      (both (FitsView (addN t h) k (Screen t d g i) (Lift t d i w) i)
        (implies (Exposes (successor t) r k (Delta t d g f i) w)
          (Exposes (addN t h) r k (Pull f (Screen t d g i)) (Lift t d i w)))))))))))))
.

Definition TranslateLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => allN (fun i => implies (ltN zero h) (implies (Fits r m f) (implies (ltN i m)
    (iffP (Lost t h m d g r f k i)
      (someMap (fun w => Exposes (successor t) r k (Delta t d g f i) w))))))))))))))
.

Definition WindowLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (iffP (Within t h m d g r f k)
      (allN (fun i => implies (ltN i m) (Passes (successor t) r k (Delta t d g f i))))))))))))))
.

Definition TargetLaw : Prop :=
allN (fun t => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun i => iffP (Whole (successor t) r (Delta t d g f i))
    (someN (fun j => both (ltN j r) (Serves t d g i (f j))))))))))
.

Definition PriceLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (iffP (Earliest t h m d g r f k) (Chart t m d g r f k)))))))))))
.

Definition CeilingLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (implies (Earliest t h m d g r f k) (leN k (least r (successor t)))))))))))))
.

Definition SufficesLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (implies (leN (least r (successor t)) k)
      (iffP (Within t h m d g r f k) (Sound t h m d g r f))))))))))))
.

Definition StableLaw : Prop :=
allN (fun t => allN (fun h => allN (fun j => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (ltN zero j) (implies (Fits r m f)
    (iffP (Earliest t h m d g r f k) (Earliest t j m d g r f k)))))))))))))
.

Definition BuildLaw : Prop :=
allN (fun t => allN (fun h => allN (fun r => allN (fun q =>
  implies (ltN zero h) (implies (leN q t) (implies (ltN q r)
    (both (Within t h (successor r) (Demo q) (Tags q r) r Prefix q)
      (Earliest t h (successor r) (Demo q) (Tags q r) r Prefix (successor q)))))))))
.

Definition BlankLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  implies (Fits r m f) (iffP (Fails t h m d g r f zero)
    (both (ltN zero m) (eqN r zero))))))))))
.

Lemma in_front t (d:Menu) g f i j x (lt : x<t) :
    Delta t d g f i j x=andb (negb (d i x)) (d (f j) x).
Proof. unfold Delta,selectBit,before. now rewrite (proj2 (Nat.ltb_lt _ _) lt). Qed.

Lemma extra t d g f i j :
    Delta t d g f i j t=negb (Nat.eqb (g i) (g (f j))).
Proof. unfold Delta,selectBit,before. now rewrite Nat.ltb_irrefl. Qed.

Theorem compress_law : CompressLaw.
Proof.
  intros t h m d g r f k i e w ran hi [same links] yes no j hj.
  destruct (no _ hj) as [a [ha [lt b]]].
  pose proof (yes _ ha lt) as u. pose proof (ran j hj) as row.
  change (e i (w a)=false) in u. change (e (f j) (w a)=true) in b.
  exists a. split;[assumption|]. split;[unfold Collapse,ltN,successor,least;lia|].
  unfold Miss,eqB,lit,Collapse,least.
  destruct (lt_dec (w a) t) as [l|l].
  - rewrite Nat.min_l by lia. rewrite in_front by exact l.
    now rewrite (same i _ hi l),(same _ _ row l),u,b.
  - rewrite Nat.min_r by lia. rewrite extra. apply Bool.negb_true_iff. apply Nat.eqb_neq.
    intro eq. pose proof (links i (f j) (w a) hi row eq ltac:(unfold leN;lia) lt) as z.
    unfold eqB in z. congruence.
Qed.

Lemma pluck t d i x :
    Probe t d i x=t \/ (x<t /\ d i x=false /\ Probe t d i x=x).
Proof.
  unfold Probe,choose,andB,notB,before.
  destruct (Nat.ltb_spec0 x t), (d i x);cbn;auto.
Qed.

Lemma hit_screen t d g f i j x (lt : x<S t) (h : Miss (Delta t d g f i) j x) :
    Probe t d i x=x /\ Screen t d g i (f j) x=true.
Proof.
  unfold Miss,eqB,lit in h. destruct (Nat.eq_dec x t) as [e|e].
  - subst x. rewrite extra in h. split;[apply probe_end|].
    rewrite withheld by lia. assumption.
  - assert (l : x<t) by lia. rewrite in_front in h by exact l.
    apply Bool.andb_true_iff in h. destruct h as [a b].
    apply Bool.negb_true_iff in a. split.
    + apply probe_pick;assumption.
    + rewrite seen by assumption. exact b.
Qed.

Theorem realize_law : RealizeLaw.
Proof.
  intros t h d g r f k i w hh. split.
  - intros a _ _. unfold Lift,eqB,off.
    destruct (pluck t d i (w a)) as [p|[l [v p]]].
    + rewrite p,withheld,Nat.eqb_refl by lia. reflexivity.
    + rewrite p,seen by assumption. assumption.
  - intros z j hj. destruct (z _ hj) as [a [ha [l u]]].
    destruct (hit_screen t d g f i j _ l u) as [e y].
    exists a. split;[exact ha|]. unfold Lift. rewrite e.
    change (w a<S t) in l. change (0<h) in hh.
    split;[unfold ltN,addN;lia|exact y].
Qed.

Theorem translate_law : TranslateLaw.
Proof.
  intros t h m d g r f k i hh ran hi. split.
  - intros [e [w [ad [v fail]]]]. exists (Collapse t w).
    apply (compress_law t h m d g r f k i e w ran hi ad v).
    exact (proj1 (view_law _ _ _ _ _) fail).
  - intros [w z]. destruct (realize_law t h d g r f k i w hh) as [a b].
    exists (Screen t d g i),(Lift t d i w). split;[apply screen_law|].
    exact (conj a (proj2 (view_law _ _ _ _ _) (b z))).
Qed.

Lemma no_gap t h m d g r f k q (ok : Within t h m d g r f k) (l : q<=k)
    (o : Fails t h m d g r f q) : False.
Proof.
  destruct o as [i [hi [e [w [v [a b]]]]]].
  apply b. apply (proj1 (ok e v q l w)). exists i. exact (conj hi a).
Qed.

Lemma pick_or t m k d w : Has t m k d w \/ ~Has t m k d w.
Proof.
  destruct (finite_search m _ (fit_dec t k d w)) as [[i [hi v]]|fail].
  - left. exists i. exact (conj hi v).
  - right. intros [i [hi v]]. exact (fail _ hi v).
Qed.

Theorem window_law : WindowLaw.
Proof.
  intros t h m d g r f k hh range. split.
  - intros ok i hi w. destruct (pick_or (S t) r k (Delta t d g f i) w) as [yes|bad];[exact yes|].
    exfalso. apply (no_gap t h m d g r f k k ok (Nat.le_refl k)).
    exists i. split;[assumption|]. apply (proj2 (translate_law _ _ _ _ _ _ _ _ _ hh range hi)).
    exists w. apply (proj1 (view_law _ _ _ _ _)). assumption.
  - intros a e v q small w. split.
    + intros [i [hi yes]]. destruct (pick_or (t+h) r q (Pull f e) w) as [good|bad];[assumption|].
      assert (o : Lost t h m d g r f q i).
      { exists e,w. exact (conj v (conj yes bad)). }
      destruct (proj1 (translate_law _ _ _ _ _ _ _ _ _ hh range hi) o) as [x z].
      exact (False_rect _ (proj2 (view_law _ _ _ _ _) z (shorter_law _ _ _ _ _ small (a i hi) x))).
    + intros [j [hj p]]. exists (f j). exact (conj (range j hj) p).
Qed.

Theorem target_law : TargetLaw.
Proof.
  intros t d g r f i. split.
  - intros [j [hj all]]. exists j. split;[exact hj|]. split.
    + pose proof (all t (Nat.lt_succ_diag_r _)) as p.
      unfold eqB,off in p. rewrite extra in p. apply Bool.negb_false_iff in p.
      now apply Nat.eqb_eq.
    + intros x hx b. unfold ltN in hx.
      pose proof (all x ltac:(unfold ltN,successor;lia)) as p.
      unfold eqB,off in p,b. rewrite in_front,b in p by assumption. exact p.
  - intros [j [hj [e v]]]. exists j. split;[assumption|].
    intros x hx. change (x<S t) in hx. unfold eqB,off.
    destruct (Nat.eq_dec x t).
    + subst x. rewrite extra,e,Nat.eqb_refl. reflexivity.
    + rewrite in_front by lia. destruct (d i x) eqn:p;[reflexivity|].
      exact (v x ltac:(unfold ltN;lia) p).
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros t h m d g r f k hh range. split.
  - intros [[i [hi c]] lim].
    destruct (proj1 (translate_law _ _ _ _ _ _ _ _ _ hh range hi) c) as [w e].
    split.
    + exists i. split;[assumption|]. exists w. split;[exact e|].
      intros q v x. apply lim. exists i. split;[assumption|].
      apply (proj2 (translate_law _ _ _ _ _ _ _ _ _ hh range hi)).
      exists v. exact x.
    + intros j hj. destruct (whole_dec (S t) r (Delta t d g f j)) as [good|bad];[left;assumption|].
      destruct (proj1 (find_law _ _ _) bad) as [q v]. right. exists q. split;[exact v|].
      destruct v as [x [z _]]. apply lim. exists j. split;[exact hj|].
      apply (proj2 (translate_law _ _ _ _ _ _ _ _ _ hh range hj)). now exists x.
  - intros [[i [hi [w [e _]]]] bound]. split.
    + exists i. split;[exact hi|]. apply (proj2 (translate_law _ _ _ _ _ _ _ _ _ hh range hi)).
      exists w. assumption.
    + intros b [j [hj y]].
      destruct (proj1 (translate_law _ _ _ _ _ _ _ _ _ hh range hj) y) as [v x].
      destruct (bound j hj) as [[l [hl all]]|[q [[_ [_ lim]] le]]].
      * destruct (x _ hl) as [a [ha [lt bad]]].
        specialize (all _ lt). unfold eqB,off in all. unfold Miss,eqB,lit in bad. congruence.
      * exact (Nat.le_trans _ _ _ le (lim _ _ x)).
Qed.

Theorem ceiling_law : CeilingLaw.
Proof.
  intros t h m d g r f k hh range p.
  destruct (proj1 (price_law _ _ _ _ _ _ _ _ hh range) p) as [[i [hi c]] _].
  destruct (bound_law _ _ _ _ c) as [a [b _]].
  unfold leN in *. unfold least. lia.
Qed.

Theorem suffices_law : SufficesLaw.
Proof.
  intros t h m d g r f k hh range b. split.
  - intro ok. apply (proj2 (KeepQuotes.exact_law _ _ _ _ _ _ _ hh)).
    split;[assumption|]. intros i hi.
    apply (proj1 (target_law _ _ _ _ _ _)).
    assert (v : Nat.min (S t) r<=k) by (unfold leN,least,successor in b;lia).
    apply (proj1 ((proj2 (threshold_law _ _ _) v) _)).
    exact ((proj1 (window_law _ _ _ _ _ _ _ _ hh range) ok) i hi).
  - intros [_ sound] e x q _. exact (sound _ x q).
Qed.

Theorem stable_law : StableLaw.
Proof.
  intros t h j m d g r f k hh hj range.
  exact (iff_trans (price_law _ _ _ _ _ _ _ _ hh range)
        (iff_sym (price_law _ _ _ _ _ _ _ _ hj range))).
Qed.

Lemma demo_hit t q r j x (qt : q<=t) (qr : q<r) (jr : j<r) (xs : x<S t) :
    Miss (Delta t (Demo q) (Tags q r) Prefix r) j x <->
    x=if j <? q then j else t.
Proof.
  unfold Miss,eqB,lit. destruct (Nat.eq_dec x t) as [eq|ne].
  - subst x. rewrite extra. unfold Prefix,Tags,choose,orB,before,sameN,zero,one.
    rewrite Nat.eqb_refl. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ jr)).
    rewrite (proj2 (Nat.ltb_ge _ _) (Nat.lt_le_incl _ _ qr)).
    destruct (Nat.ltb_spec0 j q);cbn;split;intros;first [reflexivity|lia|discriminate].
  - rewrite in_front by lia. unfold Demo,andB,before,sameN,Prefix.
    rewrite (proj2 (Nat.ltb_ge _ _) (Nat.lt_le_incl _ _ qr)).
    destruct (Nat.ltb_spec0 j q);cbn.
    + apply Nat.eqb_eq.
    + split;[discriminate|lia].
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros t h r q hh qt qr. unfold ltN in qr. unfold leN in qt.
  assert (valid : Fits r (S r) Prefix) by (intros j hj;unfold Prefix,ltN in *;lia).
  set (data:=Delta t (Demo q) (Tags q r) Prefix r).
  assert (dis : Apart (S t) (S q) data).
  { intros i j x hi hj hx a b. unfold ltN in hi,hj.
    pose proof (proj1 (demo_hit t q r i x qt qr ltac:(lia) hx) a) as u.
    pose proof (proj1 (demo_hit t q r j x qt qr ltac:(lia) hx) b) as v.
    unfold eqN. destruct (Nat.ltb_spec0 i q),(Nat.ltb_spec0 j q);lia. }
  assert (ok : Within t h (S r) (Demo q) (Tags q r) r Prefix q).
  { apply (proj2 (window_law _ _ _ _ _ _ _ _ hh valid)).
    intros i hi w. change (i<S r) in hi.
    destruct (Nat.eq_dec i r).
    - subst i. destruct (disjoint_law (S t) (S q) q data (Nat.lt_succ_diag_r _) dis w)
        as [j [hj agree]]. exists j. split;[unfold ltN in *;lia|exact agree].
    - assert (z : i<r) by lia.
      assert (a : Whole (S t) r (Delta t (Demo q) (Tags q r) Prefix i)).
      { apply (proj2 (target_law _ _ _ _ _ _)). exists i. split;[exact z|].
        apply reflexive_quote. }
      destruct a as [j [hj yes]]. exists j. split;[exact hj|]. intros k _ v. exact (yes _ v). }
  split;[exact ok|]. split.
  - exists r. split;[apply Nat.lt_succ_diag_r|].
    apply (proj2 (translate_law _ _ _ _ _ _ _ _ _ hh valid (Nat.lt_succ_diag_r r))).
    exists (fun a=>if a <? q then a else t).
    intros j hj. unfold ltN in hj.
    destruct (Nat.ltb_spec0 j q) as [u|u].
    + exists j. split;[unfold ltN,successor;lia|].
      rewrite (proj2 (Nat.ltb_lt j q) u).
      assert (a : j<S t) by lia. split;[exact a|].
      apply (proj2 (demo_hit _ _ _ j j qt qr hj a)).
      now rewrite (proj2 (Nat.ltb_lt _ _) u).
    + exists q. split;[apply Nat.lt_succ_diag_r|]. rewrite Nat.ltb_irrefl.
      split;[apply Nat.lt_succ_diag_r|].
      apply (proj2 (demo_hit _ _ _ j t qt qr hj (Nat.lt_succ_diag_r _))).
      destruct (Nat.ltb_spec0 j q);lia.
  - intros k bad. destruct (le_lt_dec k q) as [a|a];[|exact a].
    exact (False_rect _ (no_gap _ _ _ _ _ _ _ _ _ ok a bad)).
Qed.

Theorem blank_law : BlankLaw.
Proof.
  intros t h m d g r f _. split.
  - intros [i [hi [e [w [_ [_ none]]]]]]. split;[unfold ltN,zero in *;lia|].
    destruct r;[reflexivity|]. exfalso. apply none. exists 0. split;[unfold ltN;lia|].
    intros a ha. unfold ltN,zero in ha. lia.
  - intros [hm hr]. exists zero. split;[assumption|].
    exists (Screen t d g 0),(fun x=>x). split;[apply screen_law|]. split.
    + intros a ha. unfold ltN,zero in ha. lia.
    + intros [j [hj _]]. unfold eqN,zero in hr. unfold ltN in hj. lia.
Qed.
