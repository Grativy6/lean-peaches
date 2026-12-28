From Stdlib Require Import ZArith Arith Lia List.
Require Import PolynomialRows SplitRows DeepSeeds SixBits Reach.
Require RowScale OddArithmetic.
Import ListNotations.
Open Scope Z_scope.

Definition seeds : list (Z*nat) := [
  (432003,32%nat);(408324,32%nat);(591366,33%nat);(329735,32%nat);(233480,32%nat);(897033,33%nat);(604170,35%nat);(819211,32%nat);(327692,32%nat);(819213,34%nat);(917518,33%nat);(524303,32%nat);(16,32%nat);(17,33%nat);(18,34%nat);(589722,35%nat);(37,38%nat);(894885,38%nat)].
Definition ready (p:Z*nat) :=
  let '(x,q):=p in
  ((0 <=? x) && Nat.leb (q+2) (20+20) && (poly 18 x mod bits q =? 0) &&
    ((poly 18 (x+bits 20)-poly 18 x-bits q) mod bits (S q) =? 0))%bool.
Lemma tested : forallb ready seeds=true.
Proof. vm_compute; reflexivity. Qed.
Lemma planted x q : In (x,q) seeds ->
    0<=x /\ seed (poly 18) (Z.to_nat x) 20 q.
Proof.
  intro M. pose proof tested as H. apply forallb_forall with (x:=(x,q)) in H;[|auto].
  cbn [ready] in H.
  rewrite !Bool.andb_true_iff,Z.leb_le,Nat.leb_le,!Z.eqb_eq,!Z.mod_divide in H by apply nonzero.
  unfold seed. rewrite Z2Nat.id by tauto. tauto.
Qed.

Lemma keep x q : In (x,q) seeds -> forall d b,
    exists n, (b<n)%nat /\ (bits 20|Z.of_nat n-x) /\
    Nat.divide (OddArithmetic.power d) (RowScale.ways n 18).
Proof.
  intros M d b. destruct (planted x q M) as [X P].
  destruct (climb 16 _ _ _ _ _ _ _ (monic 18) P (b+d+16)%nat) as [n [L [E [_ [D _]]]]].
  exists n. split;[lia|]. split;[now rewrite Z2Nat.id in E|].
  apply bridge. rewrite poly_eq in D.
  eapply (strip (fact 18) _ _ (q+(b+d+16))).
  - vm_compute. discriminate.
  - replace (depth (fact 18)) with 16%nat by (vm_compute;reflexivity). lia.
  - exact D.
Qed.

Definition bytes := map (fun p => Z.to_nat ((fst p) mod 256)) seeds.
Close Scope Z_scope.
Lemma pair : In 37 bytes /\ In 165 bytes.
Proof. vm_compute;tauto. Qed.
Theorem attainable a d b : In a bytes -> exists n, b<n /\ n mod 256=a /\
    Nat.divide (OddArithmetic.power d) (RowScale.ways n 18).
Proof.
  intro H. unfold bytes in H. apply in_map_iff in H as [[x q] [<- M]].
  destruct (keep _ _ M d b) as [n [L [E D]]]. exists n. split;[auto|]. split;[|auto].
  apply (lower 8 20) in E;[|lia]. change (256|Z.of_nat n-x)%Z in E.
  destruct E as [t T]. change (n mod 256=Z.to_nat (x mod 256)).
  apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by (apply Z.mod_pos_bound;lia).
  change (Z.of_nat n mod 256=x mod 256)%Z.
  replace (Z.of_nat n) with (x+t*256)%Z by lia. now rewrite Z.mod_add by lia.
Qed.
Lemma cover : forallb (fun a=>negb (Nat.leb 6 (level a)) ||
    existsb (fun v=> Nat.eqb (v mod 64) a) bytes)%bool (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem forever a d b : a<64 -> 6<=level a -> exists n, b<n /\ n mod 64=a /\
    Nat.divide (OddArithmetic.power d) (RowScale.ways n 18).
Proof.
  intros A M. pose proof cover as E.
  apply forallb_forall with (x:=a) in E;[|apply in_seq;lia].
  apply Nat.leb_le in M. rewrite M in E. cbn [negb orb] in E.
  apply existsb_exists in E as [v [V H]]. apply Nat.eqb_eq in H.
  destruct (attainable v d b V) as [n [N [U J]]].
  exists n. split;[auto|]. split;[|auto].
  rewrite <-H,<-U. change (n mod 64=n mod (64*4) mod 64).
  rewrite Nat.Div0.mod_mul_r,(Nat.mul_comm 64 (_ mod 4)),Nat.Div0.mod_add,Nat.Div0.mod_mod. easy.
Qed.

Theorem exact_any b d c : scarce b d c <-> population (Nat.min d 6)<=c.
Proof.
  destruct (le_dec d 6) as [D|D].
  - rewrite Nat.min_l by lia. now apply exact_count.
  - rewrite Nat.min_r by lia. rewrite <- (exact_count b 6 c ltac:(lia)).
    split;intros H s N A;apply H;[auto| |auto|];intros a M;
      destruct (A a M) as [n [L [E T]]].
    + apply forever;[rewrite <-E;apply Nat.mod_upper_bound;lia|exact (high a 6 n ltac:(lia) E T)].
    + exists n. split;[auto|]. split;[auto|]. apply bridge. apply bridge in T.
      exact (lower 6 d _ ltac:(lia) T).
Qed.
Theorem loss b d : 6<=d -> scarce b d 17 /\ ~scarce b d 16.
Proof.
  intro D. rewrite !exact_any,Nat.min_r by lia. replace (population 6) with 17 by (vm_compute;reflexivity). lia.
Qed.
