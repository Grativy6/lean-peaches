From Stdlib Require Import NArith List Bool Lia PeanoNat.
Require Import Layouts FieldTest FiftyTwo ThreeMarks PrivateLabels Sunflower EveryVoice PrivatePart Candidates Inspect.
Import ListNotations.
Open Scope N_scope.
(* Use the checked table lemmas instead of unfolding the enumeration during unification. *)
Local Opaque grid designs winners maximal.



(* Equality of the sets of observer records, independent of their order. *)
Definition SameTeam (xs ys:list N) := forall x,In x xs <-> In x ys.
Definition Minimum (n:nat) (xs:list N) :=
  Valid xs /\ Essential xs /\ length xs=n /\ weight (pool xs)=(n+4)%nat.

(* One representative of every minimum team, with no two representing the same team. *)
Definition Census (n total:nat) (cs:list Candidates.Code) :=
  NoDup cs /\ length cs=total /\
  (forall t,In t cs -> Minimum n (rows t)) /\
  (forall xs, Minimum n xs -> exists t,In t cs /\ SameTeam xs (rows t)) /\
  (forall t s,In t cs -> In s cs -> SameTeam (rows t) (rows s) -> t=s).

Theorem weights_law (n:nat) (x:N) : In x (ofWeight n) <-> x<2048 /\ weight x=n.
Proof. unfold ofWeight. rewrite filter_In,grid_law,Nat.eqb_eq. tauto. Qed.

Theorem row_law (t:Candidates.Code) (x:N) :
    In x (rows t) <-> In x designs /\ Layouts.subset (snd t) x=true /\ Layouts.subset x (fst t)=true.
Proof. unfold rows. rewrite filter_In,andb_true_iff. tauto. Qed.

Theorem sound_law (n:nat) (t:Candidates.Code) (h:inspect n t=true) :
    Minimum n (rows t) /\ pool (rows t)=fst t /\ weight (snd t)=4%nat.
Proof.
  unfold inspect in h. cbv zeta in h. rewrite !andb_true_iff in h.
  destruct h as [[[[[len p] sz] cw] won] lost].
  apply Nat.eqb_eq in len,sz,cw. apply N.eqb_eq in p.
  assert (v:Valid (rows t)).
  { split.
    - unfold rows. apply NoDup_filter,Layouts.distinct_law.
    - intros x i. exact (proj1 (proj1 (CountPetals.row_law t x) i)). }
  assert (e:Essential (rows t)).
  { split. rewrite p. exact (above_law _ won).
    intros ys d. exact (veto_law _ (below_law _ (proj1 (forallb_forall _ _) lost ys d))). }
  refine (conj (conj v (conj e (conj len _))) (conj p cw)).
  rewrite p. exact sz.
Qed.

Theorem eligible_law (n:nat) (xs:list N) (c:N) (two:(2<=n)%nat)
    (h:Minimum n xs) (wc:weight c=4%nat) (core:forall x,In x xs -> Layouts.subset c x=true) :
    In (pool xs,c) (scan n).
Proof.
  destruct h as [v [e [len sz]]].
  pose proof (pooled_law xs v) as small.
  assert (ex:exists x,In x xs).
  { destruct xs as [|x xs]. cbn in len. lia. exists x. left. reflexivity. }
  destruct ex as [x hx].
  pose proof (trans_law _ _ _ (core x hx) (PrivateLabels.row_law _ _ hx)) as cw.
  pose proof (proj2 (weights_law (n+4) _) (conj small sz)) as u.
  pose proof (proj1 (proj1 (entire_law _ small)) (proj1 e)) as ok.
  unfold scan. apply in_flat_map. exists (pool xs). split.
  - apply filter_In. exact (conj u ok).
  - apply in_map_iff. exists c. split. reflexivity. apply filter_In. split.
    + apply weights_law. split. exact (N.le_lt_trans _ _ _ (shrink_law _ _ cw) small). exact wc.
    + unfold admits. apply andb_true_iff. split. exact cw. apply forallb_forall.
      intros w hw. unfold hits in hw. apply filter_In in hw. destruct hw as [win inside].
      apply N.eqb_eq.
      exact (PrivatePart.cover_law xs c w small (ltac:(lia)) (ltac:(lia)) wc core cw inside
        (proj2 (proj1 (essential_law _ v) e) w win inside)).
Qed.

Theorem complete_law (n:nat) (cs:list Candidates.Code) (two:(2<=n)%nat)
    (agrees:scan n=cs) (pass:forallb (inspect n) cs=true)
    (xs:list N) (h:Minimum n xs) : exists t,In t cs /\ SameTeam xs (rows t).
Proof.
  destruct h as [v [e [len sz]]].
  destruct (proj1 (EveryVoice.equality_law xs v e (ltac:(lia))) (ltac:(lia))) as [c [wc [core _]]].
  set (t:=(pool xs,c)).
  assert (ht:In t cs).
  { rewrite <-agrees. exact (eligible_law n xs c two (conj v (conj e (conj len sz))) wc core). }
  pose proof (proj1 (sound_law _ t (proj1 (forallb_forall _ _) pass t ht))) as r.
  assert (f:forall x,In x xs -> In x (rows t)).
  { intros x i. apply CountPetals.row_law. exact (conj (proj2 v _ i) (conj (core _ i) (PrivateLabels.row_law _ _ i))). }
  exists t. split. exact ht. intro x. split. exact (f x). intros ix.
  destruct (in_dec N.eq_dec x xs) as [a|missing]. assumption.
  assert (g:incl (x::xs) (rows t)).
  { intros y [a|j]. subst y. exact ix. apply f. exact j. }
  pose proof (NoDup_incl_length (NoDup_cons _ missing (proj1 v)) g) as k.
  destruct r as [_ [_ [lenR _]]]. cbn [length] in k. lia.
Qed.

Theorem identify_law (n:nat) (t:Candidates.Code) (cert:inspect n t=true)
    (x y:N) (i:In x (rows t)) (j:In y (rows t)) (d:x<>y) : N.land x y=snd t.
Proof.
  destruct (sound_law _ _ cert) as [_ [_ wc]].
  destruct (proj1 (CountPetals.row_law _ _) i) as [hx [cx _]].
  destruct (proj1 (CountPetals.row_law _ _) j) as [hy [cy _]].
  destruct (proj1 (sample_law _) hx) as [lo wx].
  destruct (proj1 (sample_law _) hy) as [hi wy].
  exact (Sunflower.same_law x y (snd t) 4 lo hi d cx cy wx wy wc).
Qed.

Theorem unique_law (n:nat) (two:(2<=n)%nat) (t s:Candidates.Code)
    (pt:inspect n t=true) (ps:inspect n s=true)
    (eq:SameTeam (rows t) (rows s)) : t=s.
Proof.
  destruct (sound_law _ _ pt) as [[v [_ [len _]]] [poolT _]].
  pose proof (proj1 (proj2 (sound_law _ _ ps))) as poolS.
  pose proof (monotone_law _ _ (fun x=>proj1 (eq x))) as h1.
  pose proof (monotone_law _ _ (fun x=>proj2 (eq x))) as h2.
  assert (first:fst t=fst s).
  { rewrite <-poolT,<-poolS. exact (N.le_antisymm _ _ (shrink_law _ _ h1) (shrink_law _ _ h2)). }
  assert (ex:exists x y,In x (rows t) /\ In y (rows t) /\ x<>y).
  { destruct v as [nd _]. destruct (rows t) as [|x [|y r]];cbn [length] in len;try lia.
    exists x,y. split. left. reflexivity. split. right. left. reflexivity.
    inversion nd as [|? ? miss _];subst. intros e. apply miss. left. symmetry. exact e. }
  destruct ex as [x [y [i [j d]]]].
  assert (second:snd t=snd s) by
    (exact (eq_trans (eq_sym (identify_law _ _ pt x y i j d))
                     (identify_law _ _ ps x y (proj1 (eq x) i) (proj1 (eq y) j) d))).
  destruct t,s. cbn in first,second. congruence.
Qed.

Theorem roster_law (n total:nat) (cs:list Candidates.Code) (two:(2<=n)%nat)
    (agrees:scan n=cs) (pass:forallb (inspect n) cs=true) (nd:NoDup cs) (len:length cs=total) :
    Census n total cs.
Proof.
  refine (conj nd (conj len (conj _ (conj (complete_law n cs two agrees pass) _)))).
  - intros t ht. exact (proj1 (sound_law _ _ (proj1 (forallb_forall _ _) pass t ht))).
  - intros t s i j h. exact (CountPetals.unique_law n two t s
      (proj1 (forallb_forall _ _) pass _ i) (proj1 (forallb_forall _ _) pass _ j) h).
Qed.

Theorem quartets_law : Census 4 96 quartets.
Proof.
  exact (roster_law 4 96 quartets (ltac:(lia)) census4_law pass4_law (proj1 Inspect.totals_law)
    (proj1 (proj2 (proj2 Inspect.totals_law)))).
Qed.

Theorem quintets_law : Census 5 2 quintets.
Proof.
  exact (roster_law 5 2 quintets (ltac:(lia)) census5_law pass5_law (proj1 (proj2 Inspect.totals_law))
    (proj1 (proj2 (proj2 (proj2 Inspect.totals_law))))).
Qed.

Theorem exact_law :
    Census 4 96 quartets /\ Census 5 2 quintets /\
    map rows quintets=[[107;110;122;234;362];[107;110;122;362;618]].
Proof. exact (conj quartets_law (conj quintets_law (proj1 both_law))). Qed.
