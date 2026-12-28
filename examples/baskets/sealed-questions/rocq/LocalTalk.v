From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages.
Import ListNotations.
Open Scope N_scope.


(* One branch can choose any next seat and any bit of that seat's own row. *)
Inductive Seat := A | B | C | D.
Definition atSeat (j:Seat) (xs:list N) :=
  nth (match j with A=>0%nat| B=>1%nat| C=>2%nat| D=>3%nat end) xs 0.

Inductive Plan :=
 | guess (t:Code)
 | ask (j:Seat) (test:N->bool) (yes no:Plan).
Fixpoint run (xs:list N) (p:Plan) : Code :=
  match p with guess t=>t | ask j f y n=>if f (atSeat j xs) then run xs y else run xs n end.
Fixpoint depth (p:Plan) : nat :=
  match p with guess _=>0%nat | ask _ _ y n=>S (Nat.max (depth y) (depth n)) end.
Fixpoint leaves (p:Plan) : list Code :=
  match p with guess t=>[t] | ask _ _ y n=>leaves y ++ leaves n end.

Definition LocalExact (u:N) (p:Plan) :=
  forall t, In t (choices u None) -> forall xs, Permutation xs (rows t) -> run xs p=t.

Theorem leaf_law (xs:list N) (p:Plan) : In (run xs p) (leaves p).
Proof.
  induction p as [t|j f y hy n hn]. left. reflexivity.
  cbn [run leaves]. apply in_or_app. destruct (f (atSeat j xs));auto.
Qed.

Theorem size_law (p:Plan) : (length (leaves p)<=2^depth p)%nat.
Proof.
  induction p as [t|j f y hy n hn]. reflexivity.
  cbn [leaves depth]. rewrite length_app,Nat.pow_succ_r'.
  pose proof (Nat.pow_le_mono_r 2 _ _ (ltac:(lia)) (Nat.le_max_l (depth y) (depth n))).
  pose proof (Nat.pow_le_mono_r 2 _ _ (ltac:(lia)) (Nat.le_max_r (depth y) (depth n))). lia.
Qed.

Local Opaque rows quartets choices multiplicity.
Theorem lengths_law (t:Code) (i:In t quartets) : length (rows t)=4%nat.
Proof.
  pose proof (proj1 (forallb_forall _ _) pass4_law t i) as h.
  unfold inspect in h. cbv zeta in h. repeat rewrite andb_true_iff in h.
  exact (proj1 (Nat.eqb_eq _ _) (proj1 (proj1 (proj1 (proj1 (proj1 h)))))).
Qed.
Theorem place_law (ls:list N) (h:length ls=4%nat) (x:N) (i:In x ls) (j:Seat) :
  exists xs,Permutation xs ls /\ atSeat j xs=x.
Proof.
  destruct (in_split _ _ i) as [a [b e]]. subst ls.
  pose proof (Permutation_middle a b x) as p.
  pose proof (eq_trans (Permutation_length p) h) as len.
  remember (a++b)%list as ys in p,len.
  destruct ys as [|r [|s [|t z]]];try discriminate.
  pose proof (Permutation_trans (perm_swap x r (s::t::z)) p) as q.
  pose proof (Permutation_trans (perm_skip r (perm_swap x s (t::z))) q) as v.
  destruct j.
  - eexists. split. exact p. reflexivity.
  - eexists. split. exact q. reflexivity.
  - eexists. split. exact v. reflexivity.
  - eexists. split. exact (Permutation_trans (perm_skip r (perm_skip s (perm_swap x t z))) v). reflexivity.
Qed.

Definition overlap (t:Code) := forallb (fun s=>existsb
   (fun x=>existsb (N.eqb x) (rows s)) (rows t)) (choices (fst t) None).
Local Transparent rows quartets choices.
Theorem overlaps_law : forallb overlap quartets=true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque rows quartets choices multiplicity.
Theorem pair_law (u:N) (t s:Code) (i:In t (choices u None)) (k:In s (choices u None)) :
  exists x, In x (rows t) /\ In x (rows s).
Proof.
  apply choices_law in i. destruct i as [m [e _]].
  pose proof (proj1 (forallb_forall _ _) overlaps_law t m) as h.
  unfold overlap in h. rewrite e in h.
  pose proof (proj1 (forallb_forall _ _) h s k) as v.
  apply existsb_exists in v. destruct v as [x [p a]].
  apply existsb_exists in a. destruct a as [y [b eq]]. apply N.eqb_eq in eq.
  subst y. exists x. auto.
Qed.

Theorem reply_law (u:N) (j:Seat) (f:N->bool) :
   exists b:bool,forall t,In t (choices u None) ->
      exists xs,Permutation xs (rows t) /\ f (atSeat j xs)=b.
Proof.
  destruct (forallb (fun t=>existsb f (rows t)) (choices u None)) eqn:e.
  - exists true. intros t i.
    pose proof (proj1 (forallb_forall _ _) e t i) as v.
    apply existsb_exists in v. destruct v as [x [m a]].
    destruct (place_law _ (lengths_law _ (proj1 (proj1 (choices_law _ _ _) i))) _ m j) as [xs [p q]].
    exists xs. rewrite q. auto.
  - exists false. intros t i.
    assert (step:exists x,In x (rows t) /\ f x=false).
    { destruct (existsb (fun x=>negb (f x)) (rows t)) eqn:v.
      - apply existsb_exists in v. destruct v as [x [m h]]. apply negb_true_iff in h. exists x. auto.
      - exfalso. apply Bool.diff_false_true. rewrite <-e at 1.
        apply forallb_forall. intros s k.
        destruct (LocalTalk.pair_law u t s i k) as [x [m a]].
        apply existsb_exists. exists x. split. exact a.
        destruct (f x) eqn:b. reflexivity. exfalso.
        assert (p:existsb (fun y=>negb (f y)) (rows t)=true).
        { apply existsb_exists. exists x. rewrite b. auto. } congruence. }
    destruct step as [x [m a]].
    destruct (place_law _ (lengths_law _ (proj1 (proj1 (choices_law _ _ _) i))) _ m j) as [xs [p q]].
    exists xs. rewrite q. auto.
Qed.

Theorem lower_law (u:N) (h:multiplicity u=5%nat) (p:Plan) (ok:LocalExact u p) :
   (4<=depth p)%nat.
Proof.
  assert (bound:forall a:Plan,incl (choices u None) (leaves a) -> (3<=depth a)%nat).
  { intros a sub. apply width_law. rewrite <-h,<-bare_law.
    exact (Nat.le_trans _ _ _ (NoDup_incl_length (SmallMessages.distinct_law u None) sub) (size_law a)). }
  destruct p as [t|j f y n].
  - assert (a:(3<=depth (guess t))%nat).
    { apply bound. intros s k. pose proof (leaf_law (rows s) (guess t)) as b.
      rewrite (ok s k _ (Permutation_refl _)) in b. exact b. }
    cbn [depth] in a. lia.
  - destruct (reply_law u j f) as [b all].
    assert (a:(3<=depth (if b then y else n))%nat).
    { apply bound. intros t i. destruct (all t i) as [xs [p e]].
      pose proof (ok t i xs p) as eq. cbn [run] in eq. rewrite e in eq.
      pose proof (leaf_law xs (if b then y else n)) as l.
      destruct b;rewrite <-eq;exact l. }
    cbn [depth]. destruct b;lia.
Qed.
