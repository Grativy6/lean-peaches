From Stdlib Require Import Arith List Lia.
Require Import AllLifts Read46 FineCells AllEndings Suffixes WidthCounts PlanTree46.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Fixpoint uniqueList (xs:list nat) :=
  match xs with
  | [] => true
  | x::s => (negb (existsb (Nat.eqb x) s) && uniqueList s)%bool
  end.

Lemma sound xs : uniqueList xs=true -> NoDup xs.
Proof.
  induction xs as [|x s I];intro h;[constructor|].
  cbn [uniqueList] in h. apply Bool.andb_true_iff in h. destruct h as [a b].
  constructor;[|now apply I]. intro m.
  assert (p:existsb (Nat.eqb x) s=true) by (apply existsb_exists;exists x;now rewrite Nat.eqb_refl).
  rewrite p in a. discriminate.
Qed.

Lemma deep_roster : positions 46 13 16 0 44.
Proof. apply row46. vm_compute;reflexivity. Qed.

Lemma seated r v : cell r v -> exists x, Nat.divide (2^16) (valueAt r x).
Proof.
  intro c. pose proof (proj1 (proj2 (unpack _ _ c))) as h.
  pose proof (reached _ _ c (16-v)) as H. now replace (v+(16-v)) with 16 in H by lia.
Qed.

Theorem deep_cell n : Nat.divide (2^16) (RowScale.ways n 46) ->
    exists v,cell (n mod 2^13) v.
Proof.
  intro p. destruct (listed _ _ _ deep_roster) as [xs [L [_ IX]]].
  assert (incl0: incl (map fst cells) xs).
  { intros r M. apply in_map_iff in M. destruct M as [[a v] [<- c]].
    destruct (seated _ _ c) as [x H]. apply IX. exists (address a x).
    split;[split;[lia|exact H]|exact (low a v c x)]. }
  assert (nd:NoDup (map fst cells)) by (apply sound;vm_compute;reflexivity).
  assert (M:In (n mod 2^13) xs) by (apply IX; exists n;split;[split;[lia|exact p]|reflexivity]).
  pose proof (back (map fst cells) xs eq_refl L nd incl0 _ M) as Q.
  apply in_map_iff in Q. destruct Q as [[r v] [<- c]]. now exists v.
Qed.

Lemma forward : forallb (fun s=>existsb (fun p=>fst p mod 512=?s) cells) roster=true.
Proof. vm_compute;reflexivity. Qed.
Lemma backward : forallb (fun p=>existsb (fun s=>fst p mod 512=?s) roster) cells=true.
Proof. vm_compute;reflexivity. Qed.
Theorem projected s : In s roster <-> exists r v,cell r v /\ r mod 512=s.
Proof.
  split.
  - intro m. pose proof (proj1 (forallb_forall _ _) forward _ m) as q.
    apply existsb_exists in q. destruct q as [[r v] [c h]].
    apply Nat.eqb_eq in h. exists r,v. now split.
  - intros [r [v [c <-]]]. pose proof (proj1 (forallb_forall _ _) backward _ c) as q.
    apply existsb_exists in q. destruct q as [a [m h]]. apply Nat.eqb_eq in h. now rewrite <-h in m.
Qed.
