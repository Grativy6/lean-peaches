From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions Edges Bill Frontier Direct.
Require Import Switch TwoStates ThirtyOne Sight Mirror.
Definition Queries := bool -> Panel.
Definition allQueries (p:Queries->Prop) := forall q,p q.
Definition twice (q:Panel) : Queries := fun _=>q.
Definition compareAt (label b d:bool) := label=false \/ b=d.
Definition consistent n (f:Panel) (q:Queries) i b j d :=
  forall t,t<n -> q b t i=true -> q d t j=true -> f t i=f t j.
Definition separates (label:bool) (g:Table) :=
  forall i j,i<43->j<43->forall b d,compareAt label b d->g i b=g j d->classes i=classes j.
Definition agreesWith n (f:Panel) (q:Queries) label (g:Table) :=
  forall i j,i<43->j<43->forall b d,compareAt label b d->g i b=g j d->consistent n f q i b j d.
Definition tests n f q label slots :=
  forall g,Within 43 slots g->agreesWith n f q label g->usable reserve reserve 42 label g.
Definition enoughPairs n f q label :=
  forall i j,i<43->j<43->forall b d,compareAt label b d->consistent n f q i b j d->classes i=classes j.

Definition UsableLaw : Prop :=
allB (fun label => allTable (fun g =>
  iffP (usable reserve reserve fortyTwo label g)
    (separates label g)))
.

Definition AdmitLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
  implies (recorded reserve reserve fortyTwo n f)
    (allTable (fun g => implies (usable reserve reserve fortyTwo label g)
       (agreesWith n f q label g)))))))
.

Definition SpareLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
  allN (fun slots => implies (ltN fourteen slots)
    (implies (recorded reserve reserve fortyTwo n f)
      (iffP (tests n f q label slots) (enoughPairs n f q label))))))))
.

Definition SectionLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
   implies (enoughPairs n f q label)
    (allB (fun b => Detect fortyTwo fifteen fifteen n f (q b)))))))
.

Definition DuplicateLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allB (fun label =>
  implies (Detect fortyTwo fifteen fifteen n f q)
    (enoughPairs n f (twice q) label)))))
.

Theorem usable_law : UsableLaw.
Proof.
  intros l g. destruct l.
  - split.
    + intros h i j x y b d pair e. destruct pair as [bad|e1]. discriminate.
      subst d. exact (proj1 (sections g) h i j x y b e).
    + intro h. apply (proj2 (sections g)). intros i j x y b e. exact (h i j x y b b (or_intror eq_refl) e).
  - split.
    + intros h i j x y b d _ e.
      exact (proj1 (common_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 g) h i j b d x y e).
    + intro h. apply (proj2 (common_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 g)).
      intros i j b d x y e. exact (h i j x y b d (or_introl eq_refl) e).
Qed.
Lemma coincide {n f} (r:recorded reserve reserve 42 n f)
   {i j} (l:i<43)(u:j<43)(e:classes i=classes j) t (k:t<n): f t i=f t j.
Proof.
  exact (signal_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 n f r _
    (proj2 (rank_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42)) i j ltac:(lia) ltac:(lia) e t k).
Qed.
Theorem admit_law : AdmitLaw.
Proof.
  intros n f q label r g ok i j l u b d comp eq t k _ _.
  exact (coincide r l u (proj1 (usable_law label g) ok i j l u b d comp eq) t k).
Qed.

Definition target (i:nat)(b:bool)(j:nat)(d:bool)(x:nat)(s:bool) : {(x=i /\ s=b) \/ (x=j /\ s=d)}+{~((x=i /\ s=b) \/ (x=j /\ s=d))}.
Proof.
  destruct (Nat.eq_dec x i),(Bool.bool_dec s b),(Nat.eq_dec x j),(Bool.bool_dec s d);
   first [left;tauto|right;tauto].
Defined.
Definition flaw i b j d : Table := fun x s => if target i b j d x s then 14 else classes x.

Theorem spare_law : SpareLaw.
Proof.
  intros n f q label slots spare r. change(14<slots)in spare. split.
  - intros passes i j l u b d comp pair.
    pose (bad:=flaw i b j d).
    assert (small:Within 43 slots bad).
    { intros x a s. pose proof (cls x a). unfold ltN,bad,flaw. destruct (target i b j d x s);lia. }
    assert (agrees:agreesWith n f q label bad).
    { intros x y a c s h _ same t k askX askY.
      pose proof (cls x a). pose proof (cls y c). unfold bad,flaw in same.
      destruct (target i b j d x s)as [X|X],(target i b j d y h)as [Y|Y].
      - destruct X as [[x1 s1]|[x1 s1]],Y as [[y1 h1]|[y1 h1]]; subst x y s h.
        + reflexivity.
        + exact (pair t k askX askY).
        + exact (eq_sym (pair t k askY askX)).
        + reflexivity.
      - lia.
      - lia.
      - exact (coincide r a c same t k). }
    pose proof (proj1 (usable_law label bad) (passes bad small agrees))as ok.
    apply (ok i j l u b d comp). unfold bad,flaw.
    destruct (target i b j d i b),(target i b j d j d);intuition congruence.
  - intros refinePairs g _ ok. apply (proj2 (usable_law label g)).
    intros i j a c b d comp eq.
    exact (refinePairs i j a c b d comp (ok i j a c b d comp eq)).
Qed.
Theorem section_law : SectionLaw.
Proof.
  intros n f q label all b i j active lim diff.
  change (15<=i /\ i+15<=42)in active. change(j<=42)in lim.
  destruct (LineItems.finite_search n
     (fun t=>q b t i=true /\ q b t j=true /\ f t i<>f t j)
     ltac:(intro t;cbv beta;destruct(q b t i),(q b t j),(f t i),(f t j);
     first [left;intuition congruence|right;intuition congruence]))as [[t [l yes]]|no].
  - exists t. exact (conj l yes).
  - assert (e:consistent n f q i b j b).
    { intros t k x y. destruct (Bool.bool_dec (f t i) (f t j)) as [eq|eq]. exact eq.
      exfalso. exact (no t k (conj x (conj y eq))). }
    pose proof (all i j ltac:(lia) ltac:(lia) b b (or_intror eq_refl) e)as a.
    pose proof (proj1 (tag_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42 _)
      (proj2 (rank_law _ _ _ _ _ Grants.fixed_law Grants.fixed_law 42)))as sep.
    exfalso. exact (diff (sep i j active lim a)).
Qed.

Theorem duplicate_law : DuplicateLaw.
Proof.
  intros n f q label det i j l t b d _ agree.
  destruct (Nat.eq_dec i j)as [equal|equal]. now subst.
  assert (x:~ (15<=i /\ i<=27)).
  { intro active. destruct (det i j ltac:(change(15<=i /\ i+15<=42);lia) ltac:(change(j<=42);lia)
       equal)as [z [lim [a [c diff]]]]. exact (diff (agree z lim a c)). }
  assert (y:~ (15<=j /\ j<=27)).
  { intro active. destruct (det j i ltac:(change(15<=j /\ j+15<=42);lia) ltac:(change(i<=42);lia)
       (not_eq_sym equal))as [z [lim [a [c diff]]]]. exact (diff (eq_sym (agree z lim c a))). }
  assert (no:forall k,~(15<=k /\ k<=27)->classes k=0).
  { intros k h. rewrite in_range. destruct ((15<=?k)&&(k<=?27))eqn:e. 2:reflexivity.
    rewrite andb_true_iff,!Nat.leb_le in e. contradiction. }
  now rewrite (no i x),(no j y).
Qed.
