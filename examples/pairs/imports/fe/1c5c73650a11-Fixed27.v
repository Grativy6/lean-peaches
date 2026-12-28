(* The raw anchors include negative arguments. Evaluate the polynomial
   first, divide by 7!, and only then take the scaled remainder. *)
From Stdlib Require Import ZArith Lia List.
Require Import Distance27 PolynomialRows.
Import ListNotations.
Open Scope Z_scope.
Open Scope bool_scope.

Definition base := falling 7 27 / fact 7.
Definition near x := base<x /\ 14*(x-base)<7*base.
Definition reference m := poly 7 (27-m) / fact 7.
Definition shows m x := (420*x) mod m.
Definition accepted p x :=
   near x /\ forall m, In m p -> shows m x=shows m (reference m).
Definition first := [20;21;22;23;24;25;26;27;28].
Definition second := 29::first.

Lemma size_rule x : near x <-> permitted x.
Proof.
  unfold near,permitted. assert (base=888030) by (vm_compute;reflexivity).
  lia.
Qed.

Theorem legal : Z.of_nat (RowScale.ways 27 7)=truth.
Proof.
  pose proof (poly_eq 27 7) as H.
  assert (v:poly 7 (Z.of_nat 27)=fact 7 * truth) by (vm_compute;reflexivity).
  apply (proj1 (Z.mul_cancel_l _ _ (fact 7) ltac:(change (fact 7) with 5040;lia))).
  exact (eq_trans (eq_sym H) v).
Qed.

Definition audit (p:list Z) :=
  forallb (fun m => (0<?m) && (shows m truth=?shows m (reference m))) p.
Lemma test p : audit p=true -> forall x,
    accepted p x <-> permitted x /\ (stride p|x-truth).
Proof.
  intros h x.
  assert (a:forall m,In m p -> 0<m /\ shows m truth=shows m (reference m)).
  { intros m b. pose proof (proj1 (forallb_forall _ _) h m b) as E.
    rewrite Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq in E. exact E. }
  assert (v:valid p) by (intros m b;exact (proj1 (a m b))).
  unfold accepted. rewrite size_rule,<-(spaced p v x truth).
  split;intros [s q];split;try assumption;intros m b.
  - change (shows m x=shows m truth). rewrite (proj2 (a m b)). now apply q.
  - rewrite <-(proj2 (a m b)). now apply q.
Qed.

Theorem exactly_two x : accepted first x <-> x=989614 \/ x=1285624.
Proof.
  assert (a:audit first=true) by (vm_compute;reflexivity).
  assert (p:stride first=296010) by (vm_compute;reflexivity).
  rewrite (test _ a),p. unfold permitted,truth.
  split;[intros [i [q h]];lia|intros [-> | ->];split;try lia].
  - exists (-1). ring.
  - exists 0. ring.
Qed.

Theorem exactly_one x : accepted second x <-> x=1285624.
Proof.
  assert (a:audit second=true) by (vm_compute;reflexivity).
  assert (p:stride second=8584290) by (vm_compute;reflexivity).
  rewrite (test _ a),p. unfold permitted,truth.
  split;[intros [i [q h]];lia|intros ->;split;[lia|]].
  exists 0. ring.
Qed.

Lemma first_spans x : accepted first x <-> permitted x /\ same first x truth.
Proof.
  assert (a:audit first=true) by (vm_compute;reflexivity).
  assert (v:valid first) by (intros m h;cbn [first In] in h;lia).
  now rewrite (test _ a),(spaced _ v).
Qed.

Lemma second_spans x : accepted second x <-> permitted x /\ same second x truth.
Proof.
  assert (a:audit second=true) by (vm_compute;reflexivity).
  assert (v:valid second) by (intros m h;cbn [first second In] in h;lia).
  now rewrite (test _ a),(spaced _ v).
Qed.

Lemma anchors m : 20<=m -> m<=34 -> shows m truth=shows m (reference m).
Proof.
  assert (a:audit (map Z.of_nat (seq 20 15))=true) by (vm_compute;reflexivity).
  intros l u. assert (p:In m (map Z.of_nat (seq 20 15))).
  { apply in_map_iff. exists (Z.to_nat m). rewrite Z2Nat.id by lia. split;[reflexivity|apply in_seq;lia]. }
  pose proof (proj1 (forallb_forall _ _) a m p) as h.
  apply Bool.andb_true_iff in h. now apply Z.eqb_eq, (proj2 h).
Qed.

Lemma reveal : reference 29= -4 /\ shows 29 truth=2 /\ shows 29 989614=20.
Proof. vm_compute;auto. Qed.
