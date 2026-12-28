(* Work inside the six-bit residue 10. Restrict by its six low bits, then
   count at width zero to decide existence beyond every cutoff. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import AffineRows PolynomialRows Suffixes WidthCounts PlanTree46.
Require RowScale.
Open Scope nat_scope.

Definition q10 := twin false (twin false (twin true
  (twin false (twin true (twin false (snd (coefficients 46))))))).
Definition cell := fork (fork (flat 10) (flat 10)) (flat 8).
Lemma checked : fits 42 5 6 q10 cell=true.
Proof. vm_compute;reflexivity. Qed.

Lemma expand x : value q10 x = poly 46 (10+64*x).
Proof.
  unfold q10. rewrite !twin_value. rewrite <- (proj2 (value_pair 46 _)).
  f_equal. ring.
Qed.

Lemma fee : exists v, fact 46=(bits 42*(2*v+1))%Z.
Proof. exists ((fact 46/bits 42)/2)%Z. vm_compute;reflexivity. Qed.

Definition present d N r := exists n,
  (N<=n /\ Nat.divide (2^d) (RowScale.ways n 46)) /\ n mod 2^6=r.

Lemma lane d i : (bits (42+d)|value q10 (Z.of_nat i))%Z <->
     Nat.divide (2^d) (RowScale.ways (10+64*i) 46).
Proof.
  rewrite expand, <-(transfer 46 42 _ _ fee), Nat2Z.inj_add,Nat2Z.inj_mul.
  reflexivity.
Qed.

Lemma nominal d : at_width 0 d cell=if d<=?10 then 1 else 0.
Proof.
  cbn [cell at_width Nat.pred merge]. destruct (d<=?10) eqn:A,(d<=?8) eqn:B;
    try apply Nat.leb_le in A;try apply Nat.leb_gt in A;try apply Nat.leb_le in B;
    try reflexivity;lia.
Qed.

Theorem ten d N : present d N 10 <-> d<=10.
Proof.
  pose proof (evaluate 42 5 d cell _ 6 0 checked) as H.
  rewrite nominal in H. destruct (d<=?10) eqn:E.
  - apply Nat.leb_le in E. split;[auto|intro].
    specialize (H N). inversion H as [|? V|];subst. destruct V as [i [B D]].
    apply lane in D. exists (10+64*i). split;[split;[lia|assumption]|].
    change ((10+64*i) mod 64=10). rewrite Nat.mul_comm, Nat.Div0.mod_add. reflexivity.
  - apply Nat.leb_gt in E. split;[|lia]. intros [n [[_ hit] a]].
    specialize (H 0). inversion H as [? V| |];subst.
    exfalso. apply (V (n/64)). split;[lia|]. apply lane.
    change (n mod 64=10) in a. replace (10+64*(n/64)) with n by
        (pose proof (Nat.div_mod n 64 ltac:(lia));lia). exact hit.
Qed.

Theorem only_ten N r : present 9 N r /\ ~present 11 N r <-> r=10.
Proof.
  pose proof (proj2 (ten 9 N) ltac:(lia)) as a.
  assert (b:~present 11 N 10) by (rewrite ten;lia).
  split;[|intros ->;auto]. intros [yes no].
  destruct (Nat.eq_dec r 10) as [h|h];[assumption|].
  pose proof (proj2 (row46 6 9 N 42) eq_refl) as S9.
  pose proof (proj2 (row46 6 11 N 41) eq_refl) as S11.
  destruct (listed _ _ _ S9) as [xs [X [DX IX]]],(listed _ _ _ S11) as [ys [Y [DY IY]]].
  assert (A:NoDup (r::10::ys)).
  { constructor.
    - intros [E|M];[congruence|]. apply no. now apply IY.
    - constructor;[intro M;apply b;now apply IY|exact DY]. }
  assert (B:incl (r::10::ys) xs).
  { intros z Hz. apply IX. destruct Hz as [<-|[<-|M]];[exact yes|exact a|].
    apply IY in M. destruct M as [n [[u [v V]] q]]. exists n. split;[split;[exact u|]|exact q].
    exists (v*4). rewrite V. replace (2^11) with (4*2^9) by reflexivity. ring. }
  pose proof (NoDup_incl_length A B). cbn [length] in *. lia.
Qed.
