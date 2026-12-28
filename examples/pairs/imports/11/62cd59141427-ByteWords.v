From Stdlib Require Import ZArith Arith Lia List.
Require Import PolynomialRows SplitRows SixBits Reach Forever.
Require RowScale ShortPrice OddArithmetic.
Import ListNotations.
Open Scope Z_scope.

Lemma byte_init : forallb (base 256) (seq 0 19)=true.
Proof. vm_compute; reflexivity. Qed.

Definition check (a:nat) :=
  (Nat.ltb (level (a mod 64)) 6 || existsb (Nat.eqb a) bytes ||
   negb (fast a 18 mod (Z.gcd 256 (fast (a+256) 18-fast a 18)) =? 0))%bool.
Lemma checked : forallb check (seq 0 256)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma last_extra : (128 | val 101 18) /\ (128 | slope 256 101).
Proof.
  unfold slope. rewrite <-!counted.
  rewrite <-!Z.mod_divide by lia. vm_compute;auto.
Qed.

Lemma necessary a t : (256 | val (a+256*t) 18) ->
   (Z.gcd 256 (slope 256 a) | val a 18).
Proof.
  intro H. pose proof (straight 256 ltac:(lia) byte_init a t) as V.
  change (256 | val (a+256*t) 18-(val a 18+Z.of_nat t*slope 256 a)) in V.
  pose proof (Z.divide_trans _ _ _ (Z.gcd_divide_l 256 (slope 256 a))
    (Z.divide_sub_r _ _ _ H V)) as R.
  pose proof (Z.divide_mul_r _ (Z.of_nat t) _ (Z.gcd_divide_r 256 (slope 256 a))) as L.
  replace (val a 18) with
     (val (a+256*t) 18-(val (a+256*t) 18-(val a 18+Z.of_nat t*slope 256 a))-
      Z.of_nat t*slope 256 a) at 1 by ring.
  exact (Z.divide_sub_r _ _ _ R L).
Qed.
Close Scope Z_scope.
Theorem read n : Nat.divide 256 (RowScale.ways n 18) -> In (n mod 256) bytes.
Proof.
  intro H. set (a:=n mod 256).
  assert (E:n mod 64=a mod 64).
  { unfold a. change (n mod 64=n mod (64*4) mod 64).
    rewrite Nat.Div0.mod_mul_r,(Nat.mul_comm 64 (_ mod 4)),Nat.Div0.mod_add,Nat.Div0.mod_mod. easy. }
  apply (bridge 8 n) in H.
  assert (U:6<=level (a mod 64)).
  { apply (high _ 6 n ltac:(lia) E),bridge. exact (lower 6 8 _ ltac:(lia) H). }
  pose proof checked as C. apply forallb_forall with (x:=a) in C;[|apply in_seq;unfold a;pose proof (Nat.mod_upper_bound n 256 ltac:(lia));lia].
  unfold check in C. rewrite !Bool.orb_true_iff,Nat.ltb_lt,existsb_exists,
    Bool.negb_true_iff,Z.eqb_neq,!counted in C.
  destruct C as [[L|[v [V T]]]|C];[lia|apply Nat.eqb_eq in T;now rewrite T|].
  exfalso. apply C,Z.mod_divide;[intro J;apply Z.gcd_eq_0 in J;lia|apply (necessary a (n/256))].
  replace (a+256*(n/256)) with n by (unfold a;pose proof (Nat.div_mod_eq n 256);lia). exact H.
Qed.

Theorem rejected b : exists n, b<n /\ n mod 256=101 /\ Nat.divide 128 (RowScale.ways n 18).
Proof.
  exists (101+256*b). split;[lia|]. split.
  - rewrite Nat.mul_comm,Nat.Div0.mod_add. easy.
  - apply (bridge 7). change (128 | val (101+256*b) 18)%Z.
    destruct last_extra as [[u U] [v V]].
    destruct (straight 256 ltac:(lia) byte_init 101 b) as [w W].
    change (val (101+256*b) 18-(val 101 18+Z.of_nat b*slope 256 101)=w*256)%Z in W.
    exists (2*w+u+Z.of_nat b*v)%Z. nia.
Qed.
Theorem different : NoDup bytes /\ length bytes=18 /\ ~In 101 bytes.
Proof.
  split.
  - assert (nodup Nat.eq_dec bytes=bytes) as E by (vm_compute;reflexivity).
    rewrite <-E. apply NoDup_nodup.
  - split;[vm_compute;reflexivity|].
    assert (existsb (Nat.eqb 101) bytes=false) by (vm_compute;reflexivity).
    intro E. rewrite <-Bool.not_true_iff_false in H. apply H,existsb_exists. exists 101;auto.
Qed.
Theorem all_in d b : (forall n, b<n -> Nat.divide (OddArithmetic.power d) (RowScale.ways n 18) ->
      In (n mod 256) bytes) <-> 8<=d.
Proof.
  split.
  - intro H. destruct (le_dec 8 d);[lia|]. destruct (rejected b) as [x [L [E T]]].
    assert (J:Nat.divide (OddArithmetic.power d) (RowScale.ways x 18)).
    { apply bridge. apply (bridge 7) in T. exact (lower d 7 _ ltac:(lia) T). }
    specialize (H x L J). rewrite E in H. exfalso. exact (proj2 (proj2 different) H).
  - intros D n _ H. apply read,(bridge 8). apply bridge in H. exact (lower 8 d _ D H).
Qed.
Theorem hit n : RowScale.hit n 18 -> In (n mod 256) bytes.
Proof.
  intro H. apply read,(bridge 8). pose proof (proj2 (ShortPrice.half_count _ _ H)) as C.
  apply bridge in C. exact (lower 8 (2*18) _ ltac:(lia) C).
Qed.
Definition consistent a b := (Nat.eqb a b || negb (Nat.eqb (a mod 64) (b mod 64)) ||
    (Nat.eqb a 37 && Nat.eqb b 165 || Nat.eqb a 165 && Nat.eqb b 37))%bool.
Lemma only : forallb (fun a=>forallb (consistent a) bytes) bytes=true.
Proof. vm_compute;reflexivity. Qed.
Theorem twins x y : In x bytes -> In y bytes -> x<y -> x mod 64=y mod 64 -> x=37 /\ y=165.
Proof.
  intros X Y L E. pose proof only as T.
  apply forallb_forall with (x:=x) in T;[|assumption].
  apply forallb_forall with (x:=y) in T;[|assumption].
  unfold consistent in T. rewrite !Bool.orb_true_iff,!Bool.andb_true_iff,Bool.negb_true_iff,
    Nat.eqb_neq,!Nat.eqb_eq in T. lia.
Qed.
