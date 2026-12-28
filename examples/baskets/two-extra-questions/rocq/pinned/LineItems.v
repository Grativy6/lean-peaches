From Stdlib Require Import Arith Bool Lia.
Require Import RunNames.

Definition Menu := nat -> nat -> bool.
Definition View := nat -> nat.
Definition allMenu (p : Menu -> Prop) := forall d,p d.
Definition someMenu (p : Menu -> Prop) := exists d,p d.
Definition someN (p : nat -> Prop) := exists i,p i.
Definition either (p q : Prop) := p \/ q.
Definition least (a b : nat) := Nat.min a b.

Definition Miss : Menu -> nat -> nat -> Prop :=
fun d i x => eqB (d i x) lit
.

Definition Whole : nat -> nat -> Menu -> Prop :=
fun t m d => someN (fun i => both (ltN i m)
  (allN (fun x => implies (ltN x t) (eqB (d i x) off))))
.

Definition Dirty : nat -> nat -> Menu -> Prop :=
fun t m d => allN (fun i => implies (ltN i m)
  (someN (fun x => both (ltN x t) (Miss d i x))))
.

Definition FitsView : nat -> nat -> Menu -> View -> nat -> Prop :=
fun t k d w i => allN (fun a => implies (ltN a k)
  (implies (ltN (w a) t) (eqB (d i (w a)) off)))
.

Definition Hit : nat -> nat -> Menu -> View -> nat -> Prop :=
fun t k d w i => someN (fun a => both (ltN a k)
  (both (ltN (w a) t) (Miss d i (w a))))
.

Definition Exposes : nat -> nat -> nat -> Menu -> View -> Prop :=
fun t m k d w => allN (fun i => implies (ltN i m) (Hit t k d w i))
.

Definition Passes : nat -> nat -> nat -> Menu -> Prop :=
fun t m k d => allMap (fun w => someN (fun i => both (ltN i m)
  (FitsView t k d w i)))
.

Definition Gap : nat -> nat -> nat -> Menu -> Prop :=
fun t m k d => both (Passes t m k d) (deny (Whole t m d))
.

Definition Apart : nat -> nat -> Menu -> Prop :=
fun t m d => allN (fun i => allN (fun j => allN (fun x =>
  implies (ltN i m) (implies (ltN j m) (implies (ltN x t)
    (implies (Miss d i x) (implies (Miss d j x) (eqN i j))))))))
.

Definition OnlyHere : nat -> Menu -> nat -> nat -> Prop :=
fun t d i x => both (Miss d i x) (allN (fun y => implies (ltN y t)
  (implies (Miss d i y) (eqN y x))))
.

Definition Dedicated : nat -> nat -> Menu -> Prop :=
fun t m d => allN (fun x => implies (ltN x t)
  (someN (fun i => both (ltN i m) (OnlyHere t d i x))))
.

Definition Permutation : nat -> Menu -> Prop :=
fun t d => both (both (Dirty t t d) (Apart t t d))
  (both (allN (fun x => implies (ltN x t) (someN (fun i => both (ltN i t) (Miss d i x)))))
    (allN (fun i => allN (fun x => allN (fun y =>
      implies (ltN i t) (implies (ltN x t) (implies (ltN y t)
        (implies (Miss d i x) (implies (Miss d i y) (eqN x y))))))))))
.

Definition Omit : nat -> nat -> View :=
fun k j a => choose (sameN a j) k a
.

Definition Demo : nat -> Menu :=
fun k i x => sameN (least i k) x
.

Definition Sufficient : nat -> nat -> nat -> Prop :=
fun t m k => allMenu (fun d => iffP (Passes t m k d) (Whole t m d))
.

Definition WholeLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  iffP (deny (Whole t m d)) (Dirty t m d))))
.

Definition ViewLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allMap (fun w =>
  iffP (deny (someN (fun i => both (ltN i m) (FitsView t k d w i))))
    (Exposes t m k d w))))))
.

Definition ItemLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  implies (Gap t m k d) (ltN k t)))))
.

Definition QuoteLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  implies (Gap t m k d) (ltN k m)))))
.

Definition SharingLaw : Prop :=
allN (fun t => allN (fun k => allMenu (fun d =>
  implies (Gap t (successor k) k d) (Apart t (successor k) d))))
.

Definition DisjointLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  implies (ltN k m) (implies (Apart t m d) (Passes t m k d))))))
.

Definition MinimalLaw : Prop :=
allN (fun t => allN (fun k => allMenu (fun d =>
  iffP (Gap t (successor k) k d)
    (both (Dirty t (successor k) d) (Apart t (successor k) d)))))
.

Definition ItemsLaw : Prop :=
allN (fun m => allN (fun k => allMenu (fun d =>
  iffP (Gap (successor k) m k d)
    (both (Dirty (successor k) m d) (Dedicated (successor k) m d)))))
.

Definition SquareLaw : Prop :=
allN (fun k => allMenu (fun d =>
  iffP (Gap (successor k) (successor k) k d) (Permutation (successor k) d)))
.

Definition BuildLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k =>
  implies (ltN k t) (implies (ltN k m) (Gap t m k (Demo k))))))
.

Definition PriceLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k =>
  iffP (someMenu (fun d => Gap t m k d)) (both (ltN k t) (ltN k m)))))
.

Definition ThresholdLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k =>
  iffP (Sufficient t m k) (leN (least t m) k))))
.

Definition ZeroLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  iffP (Passes t m zero d) (ltN zero m))))
.

Lemma finite_search n (P : nat -> Prop) (dec : forall k,{P k}+{~P k}) :
    {k | k<n /\ P k} + {forall k,k<n -> ~P k}.
Proof.
  induction n as [|n ih].
  - right. intros k hk. lia.
  - destruct ih as [[k [l h]]|f].
    + left. exists k. split;[lia|assumption].
    + destruct (dec n) as [v|v].
      * left. exists n. split;[lia|assumption].
      * right. intros k hk. destruct (Nat.eq_dec k n);[now subst k|apply f;lia].
Qed.

Lemma clean_or_miss t (d : Menu) i :
    {forall x, x<t -> d i x=false} + {exists x,x<t /\ Miss d i x}.
Proof.
  destruct (finite_search t (fun x => d i x=true) (fun x => Bool.bool_dec _ _))
      as [[x [h v]]|e].
  - right. exists x. exact (conj h v).
  - left. intros x h. specialize (e x h). now destruct (d i x).
Qed.

Lemma clean_dec t (d : Menu) i :
    {forall x, x<t -> d i x=false} + {~(forall x, x<t -> d i x=false)}.
Proof.
  destruct (clean_or_miss t d i) as [a|bad];[left;assumption|].
  right. destruct bad as [x [h u]]. intro c. specialize (c x h). unfold Miss,eqB,lit in u. congruence.
Qed.

Lemma whole_dec t m d : {Whole t m d}+{~Whole t m d}.
Proof.
  destruct (finite_search m _ (clean_dec t d)) as [[i [h u]]|e].
  - left. exists i. exact (conj h u).
  - right. intros [i [h u]]. exact (e i h u).
Qed.

Theorem whole_law : WholeLaw.
Proof.
  intros t m d. split.
  - intros no i hi. destruct (clean_or_miss t d i) as [yes|bad];[|exact bad].
    exfalso. apply no. exists i. exact (conj hi yes).
  - intros all [i [hi clean]]. destruct (all i hi) as [x [hx v]].
    specialize (clean x hx). unfold Miss,eqB,lit in v. unfold eqB,off in clean. congruence.
Qed.

Lemma test_dec t (w : View) (d : Menu) i a :
    {w a<t /\ Miss d i (w a)}+{~(w a<t /\ Miss d i (w a))}.
Proof.
  unfold Miss,eqB,lit. destruct (lt_dec (w a) t) as [h|h].
  - destruct (d i (w a)).
    + left. exact (conj h eq_refl).
    + right. intros [_ e]. discriminate.
  - right. intros [l _]. exact (h l).
Qed.

Lemma item_search t k d w i : {FitsView t k d w i} + {Hit t k d w i}.
Proof.
  destruct (finite_search k _ (test_dec t w d i)) as [[a [l p]]|f].
  - right. exists a. exact (conj l p).
  - left. intros a ha h. unfold eqB,off. destruct (d i (w a)) eqn:z;[|reflexivity].
    exact (False_rect _ (f _ ha (conj h z))).
Qed.

Lemma fit_dec t k d w i : {FitsView t k d w i} + {~ FitsView t k d w i}.
Proof.
  destruct (item_search t k d w i) as [a|bad];[left;assumption|].
  right. destruct bad as [j [l [h e]]]. intro p. specialize (p _ l h). unfold Miss,eqB,lit in e.
  unfold eqB,off in p. congruence.
Qed.

Theorem view_law : ViewLaw.
Proof.
  intros t m k d w. split.
  - intros no i hi. destruct (item_search t k d w i) as [p|b];[|assumption].
    exfalso. apply no. exists i. exact (conj hi p).
  - intros h [i [hi y]]. destruct (h i hi) as [a [u [v b]]].
    specialize (y _ u v). unfold Miss,eqB,lit in b. unfold eqB,off in y. congruence.
Qed.

Theorem item_law : ItemLaw.
Proof.
  intros t m k d [ok no].
  destruct (lt_dec k t) as [z|z];[assumption|].
  destruct (ok (fun a => a)) as [i [hi p]]. exfalso. apply no.
  exists i. split;[assumption|]. intros x hx. apply (p x);[unfold ltN in *;lia|assumption].
Qed.

Lemma finite_choices n (P : nat -> nat -> Prop)
    (h : forall i,i<n -> exists j,P i j) :
    exists f : View,forall i,i<n -> P i (f i).
Proof.
  induction n as [|n ih].
  - exists (fun x => x). intros k hk. lia.
  - destruct (ih (fun i hi => h i ltac:(lia))) as [g q].
    destruct (h n (Nat.lt_succ_diag_r _)) as [v hv].
    exists (fun i => if Nat.eq_dec i n then v else g i).
    intros i hi. destruct (Nat.eq_dec i n);[now subst i|apply q;lia].
Qed.

Lemma pick t m d (bad : ~Whole t m d) :
    exists w : View, forall i,i<m -> w i<t /\ Miss d i (w i).
Proof.
  apply (finite_choices m (fun i x => x<t /\ Miss d i x)).
  exact (proj1 (whole_law t m d) bad).
Qed.

Theorem quote_law : QuoteLaw.
Proof.
  intros t m k d [ok no].
  destruct (lt_dec k m);[assumption|].
  destruct (pick _ _ _ no) as [w h]. destruct (ok w) as [i [hi e]].
  destruct (h _ hi) as [x y].
  specialize (e i ltac:(unfold ltN in *;lia) x).
  unfold eqB,off in e. unfold Miss,eqB,lit in y. congruence.
Qed.

Lemma omit_one k j y (h : y<S k) (u : j<S k) (ne : y<>j) :
    exists a,a<k /\ Omit k j a=y.
Proof.
  unfold Omit,choose,sameN. destruct (Nat.eq_dec y k).
  - subst y. exists j. rewrite Nat.eqb_refl. lia.
  - exists y. rewrite (proj2 (Nat.eqb_neq _ _) ne). lia.
Qed.

Theorem sharing_law : SharingLaw.
Proof.
  intros t k d [ok no] i j x hi hj hx u v.
  destruct (Nat.eq_dec i j) as [eq|ne];[exact eq|].
  destruct (pick _ _ _ no) as [g bad].
  set (w:=fun a => if Nat.eq_dec (Omit k j a) i then x else g (Omit k j a)).
  destruct (ok w) as [q [hq pass]].
  destruct (Nat.eq_dec q j) as [same|diff].
  - subst q. destruct (omit_one _ _ _ hi hj ne) as [a [ha e]].
    assert (z : w a=x) by (unfold w;rewrite e;now destruct (Nat.eq_dec i i)).
    specialize (pass _ ha). rewrite z in pass. specialize (pass hx).
    unfold eqB,off in pass. unfold Miss,eqB,lit in v. congruence.
  - destruct (omit_one _ _ _ hq hj diff) as [a [ha e]].
    specialize (pass _ ha). unfold w in pass. rewrite e in pass.
    destruct (Nat.eq_dec q i).
    + subst q. specialize (pass hx). unfold eqB,off in pass. unfold Miss,eqB,lit in u. congruence.
    + destruct (bad _ hq) as [p r]. specialize (pass p).
      unfold eqB,off in pass. unfold Miss,eqB,lit in r. congruence.
Qed.

Lemma injective_count m k (P : nat -> nat -> Prop)
  (hits : forall i,i<m -> exists a,a<k /\ P i a)
  (uniq : forall i j a,i<m -> j<m -> P i a -> P j a -> i=j) : m<=k.
Proof.
  destruct (finite_choices m (fun i a => a<k /\ P i a) hits) as [tag p].
  apply (proj1 (capacity_law _ _)). exists tag. split.
  - intros i h. exact (proj1 (p _ h)).
  - apply (proj2 (label_law _ _)). intros i j hi hj e. unfold eqN in e.
    destruct (p i hi) as [_ a]. rewrite e in a. exact (uniq _ _ _ hi hj a (proj2 (p _ hj))).
Qed.

Theorem disjoint_law : DisjointLaw.
Proof.
  intros t m k d h apart w.
  destruct (finite_search m _ (fit_dec t k d w)) as [[i [hi a]]|bad].
  - exists i. exact (conj hi a).
  - assert (all : Exposes t m k d w).
    { apply (proj1 (view_law _ _ _ _ _)). intros [i [hi v]]. exact (bad _ hi v). }
    assert (m<=k).
    { apply (injective_count m k (fun i a => w a<t /\ Miss d i (w a)) all).
      intros i j a hi hj [q u] [_ v]. exact (apart i j (w a) hi hj q u v). }
    unfold ltN in h. lia.
Qed.

Theorem minimal_law : MinimalLaw.
Proof.
  intros t k d. split.
  - intro trap. split.
    + exact (proj1 (whole_law _ _ _) (proj2 trap)).
    + exact (sharing_law _ _ _ trap).
  - intros [dirty apart]. split.
    + exact (disjoint_law _ _ _ _ (Nat.lt_succ_diag_r _) apart).
    + exact (proj2 (whole_law _ _ _) dirty).
Qed.

Lemma missing_slot k (w : View) : exists x,x<S k /\ forall a,a<k -> w a<>x.
Proof.
  assert (e : forall x,{exists a,a<k /\ w a=x}+{forall a,a<k -> w a<>x}).
  { intro x. destruct (finite_search k (fun a => w a=x) (fun a => Nat.eq_dec (w a) x))
          as [[a [l u]]|no];[left;exists a;auto|right;exact no]. }
  assert (dec : forall x,{forall a,a<k -> w a<>x}+{~(forall a,a<k -> w a<>x)}).
  { intro x. destruct (e x) as [yes|no];[|left;exact no].
    right. destruct yes as [a [l u]]. intro v. exact (v a l u). }
  destruct (finite_search (S k) _ dec) as [[x [a f]]|bad].
  - exists x. exact (conj a f).
  - assert (S k<=k).
    { apply (injective_count (S k) k (fun x a => w a=x)).
      - intros x hx. destruct (e x) as [yes|no];[exact yes|exact (False_rect _ (bad x hx no))].
      - intros i j a _ _ u v. congruence. }
    lia.
Qed.

Theorem items_law : ItemsLaw.
Proof.
  intros m k d. split.
  - intros [ok no]. pose proof (proj1 (whole_law _ _ _) no) as dirty. split;[assumption|].
    intros x hx. destruct (ok (Omit k x)) as [i [hi good]].
    assert (only : forall y,y<S k -> Miss d i y -> y=x).
    { intros y hy u. destruct (Nat.eq_dec y x);[assumption|].
      destruct (omit_one k x y hy hx ltac:(assumption)) as [a [ha z]].
      specialize (good a ha). rewrite z in good. specialize (good hy).
      unfold eqB,off in good. unfold Miss,eqB,lit in u. congruence. }
    destruct (dirty i hi) as [l [h q]]. rewrite (only l h q) in q.
    exists i. exact (conj hi (conj q only)).
  - intros [dirty each]. split;[|exact (proj2 (whole_law _ _ _) dirty)].
    intro w. destruct (missing_slot k w) as [x [hx skip]].
    destruct (each x hx) as [i [hi [_ only]]]. exists i. split;[assumption|].
    intros a ha h. unfold eqB,off. destruct (d i (w a)) eqn:v;[|reflexivity].
    exact (False_rect _ (skip _ ha (only _ h v))).
Qed.

Theorem square_law : SquareLaw.
Proof.
  intros k d. split.
  - intro p. pose proof (proj1 (items_law _ _ _) p) as a.
    pose proof (sharing_law _ _ _ p) as sep.
    split;[exact (proj1 (minimal_law _ _ _) p)|]. split.
    + intros x hx. destruct (proj2 a x hx) as [i [hi [u _]]]. exists i. exact (conj hi u).
    + intros i x y hi hx hy u v. destruct (proj2 a y hy) as [j [hj [e only]]].
      pose proof (sep i j y hi hj hy v e) as eq. unfold eqN in eq. subst j. exact (only _ hx u).
  - intros [dirty _]. exact (proj2 (minimal_law _ _ _) dirty).
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros t m k ht hm. unfold ltN in ht,hm.
  assert (apart : Apart t (S k) (Demo k)).
  { intros i j x hi hj _ a b. unfold ltN in hi,hj.
    unfold Miss,Demo,eqB,sameN,lit,least in a,b.
    apply Nat.eqb_eq in a. apply Nat.eqb_eq in b. unfold eqN. lia. }
  split.
  - intro w. destruct (disjoint_law t (S k) k _ (Nat.lt_succ_diag_r _) apart w)
      as [i [hi v]].
    exists i. split;[unfold ltN in *;lia|exact v].
  - apply (proj2 (whole_law _ _ _)).
    intros i _. exists (Nat.min i k). split;[unfold ltN;lia|].
    unfold Miss,eqB,lit,Demo,sameN,least. apply Nat.eqb_refl.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros t m k. split.
  - intros [d p]. exact (conj (item_law _ _ _ _ p) (quote_law _ _ _ _ p)).
  - intros [a b]. exists (Demo k). exact (build_law _ _ _ a b).
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  intros t m k. unfold leN,least. split.
  - intro stable.
    destruct (lt_dec k t) as [ht|ht];[|lia].
    destruct (lt_dec k m) as [hm|hm];[|lia].
    destruct (build_law _ _ _ ht hm) as [p no].
    exact (False_rect _ (no (proj1 (stable _) p))).
  - intro lim. intro d. split.
    + intro ok. destruct (whole_dec t m d) as [u|u];[assumption|].
      assert (g : Gap t m k d) by exact (conj ok u).
      destruct (proj1 (price_law _ _ _) (ex_intro _ d g)) as [a b].
      unfold ltN in a,b. lia.
    + intros [i [hi u]] w. exists i. split;[assumption|].
      intros a _ b. exact (u _ b).
Qed.

Theorem zero_law : ZeroLaw.
Proof.
  intros t m d. split.
  - intro p. destruct (p (fun i => i)) as [i [hi _]].
    unfold ltN,zero in *. lia.
  - intros h w. exists zero. split;[assumption|].
    intros a ha. unfold ltN,zero in ha. lia.
Qed.
