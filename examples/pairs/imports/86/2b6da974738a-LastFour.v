From Stdlib Require Import Arith List Lia ZArith.
Require Import AffineRows PolynomialRows Suffixes WidthCounts OnlyTen OneQuery
  Moves46 SwitchQuery.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

(* In a ten-bit lane the count need only be tested at 11 and 13. *)
Lemma selected N r q e : r<1024 -> 11<=e -> e<13 ->
  (forall x, value q x=poly 46 (Z.of_nat r+1024*x)) ->
  fits 42 5 10 q (flat e)=true ->
  visible 11 10 N r /\ ~visible 13 10 N r.
Proof.
  intros a b c E F.
  assert (eq: forall d i, (bits (42+d)|value q (Z.of_nat i))%Z <->
      Nat.divide (2^d) (RowScale.ways (r+1024*i) 46)).
  { intros. rewrite E,<-(transfer 46 42 _ _ fee), Nat2Z.inj_add,Nat2Z.inj_mul. reflexivity. }
  split.
  - pose proof (evaluate 42 5 11 _ _ 10 0 F N) as A.
    cbn [at_width] in A. rewrite (proj2 (Nat.leb_le 11 e) b) in A.
    inversion A as [|? H|];subst. destruct H as [i [u v]]. apply eq in v.
    exists (r+1024*i). split;[split;[lia|assumption]|].
    change ((r+1024*i) mod 1024=r). rewrite Nat.mul_comm,Nat.Div0.mod_add.
    apply Nat.mod_small;lia.
  - pose proof (evaluate 42 5 13 _ _ 10 0 F 0) as A.
    cbn [at_width] in A. rewrite (proj2 (Nat.leb_gt 13 e) c) in A.
    inversion A as [? H| |];subst. intros [n [[_ hit] rem]].
    apply (H (n/1024)). split;[lia|]. apply eq.
    change (n mod 1024=r) in rem. replace (r+1024*(n/1024)) with n by
      (pose proof (Nat.div_mod n 1024 ltac:(lia));lia). exact hit.
Qed.

Definition v293 := (twin false (twin true (twin false (twin false (twin true (twin false (twin false (twin true (twin false (twin true (snd (coefficients 46)))))))))))).
Definition v541 := (twin true (twin false (twin false (twin false (twin false (twin true (twin true (twin true (twin false (twin true (snd (coefficients 46)))))))))))).
Definition v549 := (twin true (twin false (twin false (twin false (twin true (twin false (twin false (twin true (twin false (twin true (snd (coefficients 46)))))))))))).
Definition v605 := (twin true (twin false (twin false (twin true (twin false (twin true (twin true (twin true (twin false (twin true (snd (coefficients 46)))))))))))).

Definition four := [293;541;549;605].
Lemma each N r : In r four -> visible 11 10 N r /\ ~visible 13 10 N r.
Proof.
  intro H. destruct H as [<-|[<-|[<-|[<-|[]]]]].
  - apply (selected _ _ v293 12);try lia.
    + intro x. unfold v293. rewrite !twin_value, <-(proj2 (value_pair 46 _)). f_equal. ring.
    + vm_compute;reflexivity.
  - apply (selected _ _ v541 11);try lia.
    + intro x. unfold v541. rewrite !twin_value, <-(proj2 (value_pair 46 _)). f_equal. ring.
    + vm_compute;reflexivity.
  - apply (selected _ _ v549 12);try lia.
    + intro x. unfold v549. rewrite !twin_value, <-(proj2 (value_pair 46 _)). f_equal. ring.
    + vm_compute;reflexivity.
  - apply (selected _ _ v605 11);try lia.
    + intro x. unfold v605. rewrite !twin_value, <-(proj2 (value_pair 46 _)). f_equal. ring.
    + vm_compute;reflexivity.
Qed.

Lemma loss N r : visible 11 10 N r /\ ~visible 13 10 N r <-> In r four.
Proof.
  split;[|apply each]. intros [yes no].
  destruct (in_dec Nat.eq_dec r four) as [m|m];[assumption|].
  destruct (listed _ _ _ (proj2 (meaning 11 10 N 48) eq_refl)) as [xs [X [DX IX]]].
  destruct (listed _ _ _ (proj2 (meaning 13 10 N 44) eq_refl)) as [ys [Y [DY IY]]].
  assert (A:NoDup (r::four++ys)).
  { constructor.
    - rewrite in_app_iff. intros [H|H];[contradiction|]. apply no. now apply IY.
    - apply NoDup_app.
      + unfold four. repeat constructor;cbn;lia.
      + assumption.
      + intros z M V. apply (proj2 (each N z M)). now apply IY. }
  assert (B:incl (r::four++ys) xs).
  { intros z M. apply IX. destruct M as [<-|M];[exact yes|].
    apply in_app_iff in M. destruct M as [H|H];[exact (proj1 (each N z H))|].
    apply (monotone 11 13 10 N z);[lia|now apply IY]. }
  pose proof (NoDup_incl_length A B). cbn [length four app] in *. lia.
Qed.

Lemma same w : w<10 -> rows 11 w=rows 13 w.
Proof.
  assert (c:forallb (fun j=>rows 11 j=?rows 13 j) (seq 0 10)=true) by (vm_compute;reflexivity).
  intro h. apply Nat.eqb_eq. apply (proj1 (forallb_forall _ _) c). apply in_seq;lia.
Qed.

Theorem exact_late w N r : w<=10 -> (afterTest N w r <->
    w=10 /\ (r=293 \/ r=541 \/ r=549 \/ r=605)).
Proof.
  intro h. rewrite later_test.
  destruct (Nat.eq_dec w 10) as [->|u].
  - rewrite loss. cbn [four In]. intuition congruence.
  - split;[|lia]. intros [a b]. exfalso. apply b.
    apply (stable 11 13 w N r);[lia|apply same;lia|assumption].
Qed.
