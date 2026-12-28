From Stdlib Require Import Arith Lia List.
Require Import Moves46 Echo46.
Open Scope nat_scope.
Open Scope bool_scope.

Lemma rising a b : a<b -> sweep 9 a < sweep 9 b.
Proof.
  intro h. unfold sweep,later. change (mass 9) with 11.
  assert (p : 2^a < 2^b) by (apply Nat.pow_lt_mono_r;lia).
  assert (shift : forall r, 2^(a-r)<=2^(b-r)).
  { intro r. apply Nat.pow_le_mono_r;lia. }
  pose proof (shift 2). pose proof (shift 3). pose proof (shift 4).
  pose proof (shift 5). pose proof (shift 6). lia.
Qed.

Lemma floor46 a : 48<=sweep 9 a.
Proof. destruct a;[vm_compute;lia|]. pose proof (rising 0 (S a) ltac:(lia)) as h.
  change (sweep 9 0) with 48 in h. lia.
Qed.
Lemma normal9 u : 8<=u -> rows 9 u=sweep 9 (u-8).
Proof. intro h. pose proof (all_widths 9 ltac:(lia) (u-8)) as E.
  now replace (9-1+(u-8)) with u in E by lia.
Qed.
Lemma normal11 v : 10<=v -> rows 11 v=sweep 9 (v-10).
Proof. intro h. pose proof (all_widths 11 ltac:(lia) (v-10)) as E.
  replace (11-1+(v-10)) with v in E by lia. exact E.
Qed.

Definition early u v := ((u<=?5)&&(v=?u) || (7<=?u)&&(v=?u+2))%bool.
Lemma table : forallb (fun u => (rows 9 u <=? 44) &&
    forallb (fun v => (rows 11 v <=? 44) &&
      Bool.eqb (rows 9 u =? rows 11 v) (early u v)) (seq 0 10)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma column u : u<8 -> rows 9 u<=44 /\ forall v,v<10 ->
    rows 11 v<=44 /\ (rows 9 u=rows 11 v <-> (u<=5 /\ v=u) \/ (7<=u /\ v=u+2)).
Proof.
  intro h. pose proof (proj1 (forallb_forall _ _) table u (proj2 (in_seq 8 0 u) ltac:(lia))) as a.
  apply Bool.andb_true_iff in a. destruct a as [a b].
  split;[now apply Nat.leb_le|]. intros v hv.
  pose proof (proj1 (forallb_forall _ _) b v (proj2 (in_seq 10 0 v) ltac:(lia))) as P.
  apply Bool.andb_true_iff in P. destruct P as [A B].
  split;[now apply Nat.leb_le|]. apply (proj1 (Bool.eqb_true_iff _ _)) in B.
  rewrite <-Nat.eqb_eq, B. unfold early.
  rewrite Bool.orb_true_iff,!Bool.andb_true_iff,!Nat.leb_le,!Nat.eqb_eq. tauto.
Qed.

Theorem match_all u v :
    rows 9 u=rows 11 v <-> (u<=5 /\ v=u) \/ (7<=u /\ v=u+2).
Proof.
  destruct (lt_dec u 8) as [a|a],(lt_dec v 10) as [b|b].
  - exact (proj2 (proj2 (column u a) v b)).
  - rewrite normal11 by lia. pose proof (proj1 (column u a)). pose proof (floor46 (v-10)). lia.
  - rewrite normal9 by lia. pose proof (proj1 (proj2 (column 0 ltac:(lia)) v b)).
    pose proof (floor46 (u-8)). lia.
  - rewrite normal9,normal11 by lia.
    destruct (Nat.lt_trichotomy (u-8) (v-10)) as [h|[h|h]].
    + pose proof (rising _ _ h). lia.
    + rewrite h. lia.
    + pose proof (rising _ _ h). lia.
Qed.

Theorem unmatched u : (forall v, rows 9 u<>rows 11 v) <-> u=6.
Proof.
  split.
  - intro H. pose proof (H u). pose proof (H (u+2)).
    pose proof (match_all u u). pose proof (match_all u (u+2)). lia.
  - intros h v E. apply match_all in E. lia.
Qed.
