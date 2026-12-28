From Stdlib Require Import Arith Lia List.
Require Import Moves46.
Open Scope nat_scope.

Lemma repeated_mass d e : 8<=d -> d<e -> (mass d=mass e <-> 12<=d \/ d=9 /\ e=11).
Proof.
  intros h k. destruct (le_dec 12 d).
  - rewrite !settled by lia. lia.
  - unfold mass. repeat match goal with
    | |- context[?x =? ?v] => let H:=fresh in
        destruct (x =? v) eqn:H;[apply Nat.eqb_eq in H | apply Nat.eqb_neq in H];try lia
    end;lia.
Qed.

Theorem repeat_iff d e t : 8<=d -> d<e ->
    (rows d (d-1+t)=rows e (e-1+t) <-> 12<=d \/ d=9 /\ e=11).
Proof.
  intros h k. rewrite !all_widths by lia. unfold sweep.
  rewrite Nat.add_cancel_r, Nat.mul_cancel_r by (apply Nat.pow_nonzero;lia).
  now apply repeated_mass.
Qed.

Lemma before_pair : forallb (fun w => negb (rows 9 w =? rows 11 (w+2))) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem edge w : rows 9 w=rows 11 (w+2) <-> 7<=w.
Proof.
  destruct (le_dec 7 w) as [u|u].
  - destruct (Nat.eq_dec w 7) as [E|E].
    + subst. split;[lia|intro;vm_compute;reflexivity].
    + replace (w+2) with (11-1+(w-8)) by lia.
      replace w with (9-1+(w-8)) at 1 by lia.
      rewrite repeat_iff by lia. lia.
  - pose proof (proj1 (forallb_forall _ _) before_pair w (proj2 (in_seq 7 0 w) ltac:(lia))) as h.
    apply Bool.negb_true_iff in h. apply Nat.eqb_neq in h. lia.
Qed.

Theorem tri d : 8<=d ->
    rows d (d-1)=mass d+37 /\ rows d d=2*mass d+37 /\ rows d (d+1)=4*mass d+37.
Proof.
  intro h. pose proof (all_widths d h 0) as a. pose proof (all_widths d h 1) as b.
  pose proof (all_widths d h 2) as c.
  replace (d-1+0) with (d-1) in a by lia. replace (d-1+1) with d in b by lia.
  replace (d-1+2) with (d+1) in c by lia.
  rewrite a,b,c. unfold sweep. change (later 0) with 37. change (later 1) with 37.
  change (later 2) with 37. cbn [Nat.pow]. lia.
Qed.

Lemma below : forallb (fun d => Bool.eqb
   (2*rows d (d-1)+rows d (d+1)=?3*rows d d) ((1<=?d)&&(d<=?4))%bool) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet d : 2*rows d (d-1)+rows d (d+1)=3*rows d d <-> (1<=d /\ d<=4) \/ 8<=d.
Proof.
  destruct (le_dec 8 d) as [h|h].
  - destruct (tri d h) as [a [b c]]. rewrite a,b,c. lia.
  - pose proof (proj1 (forallb_forall _ _) below d (proj2 (in_seq 8 0 d) ltac:(lia))) as a.
    apply (proj1 (Bool.eqb_true_iff _ _)) in a.
    rewrite <-Nat.eqb_eq,a,Bool.andb_true_iff,!Nat.leb_le. lia.
Qed.

Definition pulse t :=
  if t=?1 then 8 else if t=?2 then 10 else if t=?3 then 11 else
    if t=?4 then 4 else if t=?5 then 4 else 0.

Lemma cancel d t : 2*sweep d t + sweep d (t+2) = 3*sweep d (t+1) + pulse t.
Proof.
  destruct (le_dec 6 t) as [h|h].
  - replace (t+2) with (S (S t)) by lia. rewrite Nat.add_1_r.
    rewrite (twice d (S t)), (twice d t) by lia.
    assert (E:pulse t=0).
    { unfold pulse. repeat match goal with |- context[t =? ?i] =>
      rewrite (proj2 (Nat.eqb_neq t i) ltac:(lia)) end. reflexivity. }
    lia.
  - assert (A:2*later t+later (t+2)=3*later (t+1)+pulse t).
    { destruct t as [|[|[|[|[|[|t]]]]]];try lia;vm_compute;reflexivity. }
    unfold sweep. rewrite !Nat.pow_add_r. change (2^2) with 4. change (2^1) with 2. nia.
Qed.

Theorem histogram d t : 8<=d ->
  2*rows d (d-1+t) + rows d (d-1+t+2) = 3*rows d (d-1+t+1) + pulse t.
Proof.
  intro h. rewrite <-!Nat.add_assoc. rewrite !all_widths by lia. apply cancel.
Qed.
