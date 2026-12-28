From Stdlib Require Import Reals List Permutation Lra Lia.
Require Import SixSamples Exchange SixthPoint ManyChoices.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation Point := (Pt R).
Local Abbreviation Curve := (Poly R).
Local Abbreviation atP := (SixSamples.atP R Rplus Rmult).

Definition FullSet (w:list Point) :=
  exists a b c d e f, Basis a b c d e f /\ Permutation [a;b;c;d;e;f] w.
Definition Stencil (s:Point->Prop) := exists p h, 0<h /\ forall x, s x <-> Sample p h x.
Definition NoFit (w:list Point) :=
  forall q:Curve, (forall x, In x w -> atP q x=0) -> Vanishes q.
Definition Win (slots:list (Point->Prop)) (w:list Point) :=
  Forall2 (fun s x => s x) slots w /\ NoFit w.

Theorem symmetric_law : SymmetricRows FullSet.
Proof.
  intros l r p [a [b [c [d [e [f [h g]]]]]]]. exists a,b,c,d,e,f.
  split;[exact h|]. exact (Permutation_trans g p).
Qed.

Theorem distinct_law : DistinctRows FullSet.
Proof.
  intros l [a [b [c [d [e [f [h g]]]]]]].
  destruct (proj1 h 0 1 2 3 4 5) as [w [i [j [k [u [m n]]]]]].
  apply (Permutation_NoDup g). apply (NoDup_map_inv (atP w)).
  cbn [map]. rewrite i,j,k,u,m,n.
  repeat constructor; simpl;intuition lra.
Qed.

Theorem nofit_law {xs:list Point} (g:FullSet xs) : NoFit xs.
Proof.
  destruct g as [a [b [c [d [e [f [h p]]]]]]]. intros q z.
  apply (proj2 h q). unfold Values. repeat split;apply z;apply (Permutation_in _ p);simpl;tauto.
Qed.

Theorem front_law {x:Point} {xs:list Point} (g:FullSet (x::xs)) :
    exists a b c d e, Basis x a b c d e /\ Permutation [a;b;c;d;e] xs.
Proof.
  destruct g as [a [b [c [d [e [f [h0 p0]]]]]]].
  pose proof (Permutation_in x (Permutation_sym p0) (or_introl eq_refl)) as r.
  pose proof (rotate_law _ _ _ _ _ _ h0) as h1.
  pose proof (Permutation_trans (Permutation_sym (Permutation_cons_append _ _)) p0) as p1.
  cbn [app] in p1.
  pose proof (rotate_law _ _ _ _ _ _ h1) as h2.
  pose proof (Permutation_trans (Permutation_sym (Permutation_cons_append _ _)) p1) as p2.
  cbn [app] in p2.
  pose proof (rotate_law _ _ _ _ _ _ h2) as h3.
  pose proof (Permutation_trans (Permutation_sym (Permutation_cons_append _ _)) p2) as p3.
  cbn [app] in p3.
  pose proof (rotate_law _ _ _ _ _ _ h3) as h4.
  pose proof (Permutation_trans (Permutation_sym (Permutation_cons_append _ _)) p3) as p4.
  cbn [app] in p4.
  pose proof (rotate_law _ _ _ _ _ _ h4) as h5.
  pose proof (Permutation_trans (Permutation_sym (Permutation_cons_append _ _)) p4) as p5.
  cbn [app] in p5.
  destruct r as [r|[r|[r|[r|[r|[r|r]]]]]];try contradiction;subst x.
  - do 5 eexists. split. exact h0. exact (Permutation_cons_inv p0).
  - do 5 eexists. split. exact h1. exact (Permutation_cons_inv p1).
  - do 5 eexists. split. exact h2. exact (Permutation_cons_inv p2).
  - do 5 eexists. split. exact h3. exact (Permutation_cons_inv p3).
  - do 5 eexists. split. exact h4. exact (Permutation_cons_inv p4).
  - do 5 eexists. split. exact h5. exact (Permutation_cons_inv p5).
Qed.

Theorem replace_law {S:Point->Prop} (s:Stencil S) : Replaceable FullSet S.
Proof.
  destruct s as [p [h [pos inc]]]. intros x xs full.
  destruct (front_law full) as [a [b [c [d [e [g rel]]]]]].
  destruct (exchange_law g p h pos) as [z [mem t]].
  exists z. split. exact (proj2 (inc z) mem).
  exists a,b,c,d,e,z. split. exact t. exact (Permutation_app_tail [z] rel).
Qed.

Theorem lower_law (slots:list (Point->Prop)) (len:length slots=6%nat)
    (hs:forall S, In S slots -> Stencil S) : Many 720 (Win slots).
Proof.
  set (start:=[(0,0);(1,0);(-1,0);(0,1);(0,-1);(1,1)]:list Point).
  assert (h:FullSet (start++[])).
  { do 6 eexists. split. exact initial_law. apply Permutation_refl. }
  pose proof (factorial_law symmetric_law distinct_law slots
      (fun s e=> replace_law (hs s e)) start [] (eq_sym len) h) as g.
  rewrite len in g. refine (many_law g _).
  intros w [t a]. exact (conj t (nofit_law a)).
Qed.
