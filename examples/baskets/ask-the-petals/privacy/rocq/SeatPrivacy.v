From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk FourReplies.
Import ListNotations.
Open Scope N_scope.


(* The listener hears the ordered answers, including the point of termination. *)
Fixpoint transcript (xs:list N) (p:Plan) : list bool :=
  match p with
  | guess _ => []
  | ask j f y n => let b:=f (atSeat j xs) in
                   b::(if b then transcript xs y else transcript xs n)
  end.
Definition Quiet (p:Plan) (t:Code) :=
  forall xs ys, Permutation xs (rows t) -> Permutation ys (rows t) -> transcript xs p=transcript ys p.
Local Opaque quartets rows choices.
Theorem restrict_law (j:Seat) (f:N->bool) (y n:Plan) (t:Code)
    (i:In t quartets) (x:N) (m:In x (rows t)) (h:Quiet (ask j f y n) t) :
    Quiet (if f x then y else n) t /\
    run (rows t) (ask j f y n)=run (rows t) (if f x then y else n).
Proof.
  destruct (place_law _ (lengths_law t i) _ m j) as [zs [p z]].
  assert (fixed:forall xs,Permutation xs (rows t) -> f (atSeat j xs)=f x).
  { intros xs a. pose proof (h xs zs a p) as e. cbn [transcript] in e.
    rewrite z in e. injection e. auto. }
  split.
  - intros xs ys a b. pose proof (h xs ys a b) as e.
    cbn [transcript] in e. rewrite (fixed _ a),(fixed _ b) in e.
    destruct (f x);injection e;auto.
  - cbn [run]. rewrite (fixed _ (Permutation_refl _)). destruct (f x);reflexivity.
Qed.
Theorem common_law (p:Plan) (t s:Code) (i:In t quartets) (k:In s quartets)
    (x:N) (m:In x (rows t)) (b:In x (rows s)) (a:Quiet p t) (c:Quiet p s) :
    run (rows t) p=run (rows s) p.
Proof.
  induction p as [r|j f y ih n ig]. reflexivity.
  destruct (restrict_law j f y n t i x m a) as [h e].
  destruct (restrict_law j f y n s k x b c) as [l d].
  rewrite e,d. destruct (f x);auto.
Qed.
Theorem at_most_one_law (u:N) (p:Plan) (ok:LocalExact u p)
    (t s:Code) (i:In t (choices u None)) (k:In s (choices u None))
    (a:Quiet p t) (b:Quiet p s) : t=s.
Proof.
  destruct (LocalTalk.pair_law _ _ _ i k) as [x [m z]].
  pose proof (common_law p t s (proj1 (proj1 (choices_law _ _ _) i))
    (proj1 (proj1 (choices_law _ _ _) k)) x m z a b) as e.
  rewrite (ok t i _ (Permutation_refl _)),(ok s k _ (Permutation_refl _)) in e. exact e.
Qed.

Definition firstCheck (t:Code) :=
  let ts:=choices (fst t) None in
  let top:=hd (0,0) ts in
  if Nat.eqb (length ts) 5 then forallb (fun x=>test ts [3;5;9;17;6] x &&
    test ts [3;5;9;17] x) (rows top) else true.
Local Transparent quartets rows choices.
Theorem first_table_law : forallb firstCheck quartets=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque quartets rows choices test.
Theorem sharp_law (u:N) (h:multiplicity u=5%nat) :
    exists t,In t (choices u None) /\ Quiet (interview u) t.
Proof.
  pose proof (eq_trans (bare_law u) h) as n.
  set (t:=hd (0,0) (choices u None)).
  assert (mem:In t (choices u None)).
  { unfold t. destruct (choices u None) as [|a b];try discriminate. left. reflexivity. }
  destruct (proj1 (choices_law _ _ _) mem) as [i [p _]].
  pose proof (proj1 (forallb_forall _ _) first_table_law t i) as v.
  unfold firstCheck in v. rewrite p in v. cbv zeta in v. rewrite n in v. cbn [Nat.eqb] in v.
  pose proof (proj1 (forallb_forall _ _) v) as good.
  assert (pr:forall xs,Permutation xs (rows t) -> transcript xs (interview u)=[true;true;true]).
  { intros xs g. pose proof (eq_trans (Permutation_length g) (lengths_law _ i)) as len.
    destruct xs as [|a [|b [|c r]]];try discriminate.
    pose proof (proj1 (proj1 (andb_true_iff _ _) (good a (Permutation_in _ g (ltac:(now left)))))) as ha.
    pose proof (proj1 (proj1 (andb_true_iff _ _) (good b (Permutation_in _ g (ltac:(right;now left)))))) as hb.
    pose proof (proj2 (proj1 (andb_true_iff _ _) (good c (Permutation_in _ g (ltac:(right;right;now left)))))) as hc.
    unfold interview. cbv zeta. rewrite n.
    cbn [Nat.eqb tree transcript atSeat nth select]. rewrite ha,hb,hc. reflexivity. }
  exists t. split. exact mem.
  intros xs ys a b. rewrite (pr xs a),(pr ys b). reflexivity.
Qed.
