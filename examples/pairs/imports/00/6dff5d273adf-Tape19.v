(* The ordinary count, factored by Room B's falling polynomial. *)
From Stdlib Require Import List Arith PeanoNat Bool ZArith Znumtheory Lia.
Require Import PolynomialRows SlopeAt.
Require RowScale.
Import ListNotations.
Open Scope Z_scope.

Definition unit (p:Z) (d:nat) := p^Z.of_nat d.
Lemma succ p d : unit p (S d)=p*unit p d.
Proof. unfold unit. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;easy. Qed.
Lemma positive p d : 0<p -> 0<unit p d.
Proof. intro P. apply Z.pow_pos_nonneg;lia. Qed.
Lemma down p m n : (m<=n)%nat -> (unit p m | unit p n).
Proof.
  intro L;induction L;[apply Z.divide_refl|rewrite succ;apply Z.divide_mul_r;easy].
Qed.
Lemma cancel p d g a : 0<p -> Z.gcd p g=1 ->
    (unit p d|g*a) -> (unit p d|a).
Proof.
  intros P G. revert a. induction d;intros a X;[apply Z.divide_1_l|].
  rewrite succ in X |- *. destruct X as [v V].
  assert (D : (p|g*a)) by (exists (v*unit p d);rewrite V;ring).
  apply Z.gauss in D as [r ->] ;[|easy].
  assert (E : g*r=v*unit p d).
  { apply (proj1 (Z.mul_cancel_r _ _ p ltac:(lia)));nia. }
  destruct (IHd r (ex_intro _ v E)) as [u ->]. exists u;ring.
Qed.
Lemma congr p x y : 0<p -> (p|y-x) <-> y mod p=x mod p.
Proof.
  intro P;split.
  - intros [u U]. symmetry. apply Z.mod_unique with (x/p+u);[left;apply Z.mod_pos_bound;easy|].
    pose proof (Z.div_mod x p ltac:(lia));nia.
  - intro U. exists (y/p-x/p). rewrite !Z.mod_eq in U by lia;nia.
Qed.
Lemma rem p x : 0<p -> (p|x-x mod p).
Proof. intro H. exists (x/p). rewrite Z.mod_eq by lia;ring. Qed.
Definition target : Z := 2^1031.
Definition err (x:Z) := poly 16 x-fact 16*target.
Definition hits d x := (unit 19 d|err x).
Definition agrees d n := (RowScale.ways n 16 mod 19^d = 2^1031 mod 19^d)%nat.

Lemma actual d n : agrees d n <-> hits d (Z.of_nat n).
Proof.
  unfold agrees,hits,err. rewrite <-Nat2Z.inj_iff, !Nat2Z.inj_mod,!Nat2Z.inj_pow.
  rewrite poly_eq,<-Z.mul_sub_distr_l. change
    (Z.of_nat (RowScale.ways n 16) mod unit 19 d=target mod unit 19 d <->
      (unit 19 d|fact 16*(Z.of_nat (RowScale.ways n 16)-target))).
  rewrite <-congr by (apply positive;lia). split.
  - intro H. apply Z.divide_mul_r;easy.
  - intro H. apply (cancel 19 d (fact 16) _ ltac:(lia) ltac:(vm_compute;reflexivity) H).
Qed.

Lemma local_slope a : slope a err (dp a 16).
Proof.
  intros p x y X Y. destruct (dp_ok a 16 p x y X Y) as [t V].
  exists t. unfold err. rewrite <-V. ring.
Qed.
Lemma same p x y : (p|y-x) -> (p|err x) -> (p|err y).
Proof.
  intros D [v V].
  destruct (local_slope x p x y ltac:(rewrite Z.sub_diag;apply Z.divide_0_r) D) as [t T].
  destruct D as [u U]. exists (v+u*(dp x 16+p*t)). rewrite U in T. rewrite V in T. nia.
Qed.
Lemma lower d e x : (d<=e)%nat -> hits e x -> hits d x.
Proof. intros D H. apply (Z.divide_trans _ _ _ (down 19 d e D) H). Qed.

Lemma reversible p x y : (p|y-x) -> ((p|err x) <-> (p|err y)).
Proof.
  intro D. split;[apply same;easy|].
  apply same. replace (x-y) with (-(y-x)) by ring. now apply Z.divide_opp_r.
Qed.
Definition check x :=
 ((Bool.eqb (Z.eqb (err x mod 361) 0) (Z.eqb (x mod 19) 5)) &&
  (negb (Z.eqb (x mod 19) 5) || Z.eqb (dp x 16 mod 19) 0) &&
  (Bool.eqb (Z.eqb (err x mod 6859) 0) (Z.eqb x 214 || Z.eqb x 290)))%bool.
Theorem checked : forallb (fun i=>check (Z.of_nat i)) (seq 0 361)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma facts x : 0<=x<361 ->
   ((361|err x)<->x mod 19=5) /\
   (x mod 19=5 -> (19|dp x 16)) /\
   ((6859|err x)<->x=214 \/ x=290).
Proof.
  intro X. pose proof checked as C. rewrite forallb_forall in C.
  specialize (C (Z.to_nat x) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in C by lia.
  unfold check in C. rewrite !andb_true_iff,!Bool.eqb_true_iff in C.
  rewrite <-!Z.mod_divide by lia.
  destruct C as [[A B] D]. split.
  - rewrite <- (Z.eqb_eq (err x mod 361) 0), A,Z.eqb_eq. easy.
  - split.
    + intro E. rewrite E,Z.eqb_refl in B. apply Z.eqb_eq. exact B.
    + rewrite <- (Z.eqb_eq (err x mod 6859) 0), D,orb_true_iff,!Z.eqb_eq;easy.
Qed.
Lemma small x : hits 2 x <-> x mod 19=5.
Proof.
  change ((361|err x)<->x mod 19=5).
  pose proof (Z.mod_pos_bound x 361 ltac:(lia)) as L.
  rewrite <-(reversible 361 _ _ (rem 361 x ltac:(lia))).
  rewrite (proj1 (facts _ L)).
  replace ((x mod 361) mod 19) with (x mod 19);[easy|].
  symmetry. apply (congr 19 x (x mod 361) ltac:(lia)).
  destruct (rem 361 x ltac:(lia)) as [u U]. exists (-19*u);lia.
Qed.
Lemma second x : hits 3 x <-> x mod 361=214 \/ x mod 361=290.
Proof.
  set (r:=x mod 361). pose proof (Z.mod_pos_bound x 361 ltac:(lia)) as L. fold r in L.
  destruct (facts r L) as [A [B C]]. change ((6859|err x) <-> r=214 \/ r=290).
  rewrite <-C. pose proof (rem 361 x ltac:(lia)) as D;fold r in D.
  assert (V : (361 |err r) -> (6859|err x-err r)).
  { intro K. destruct (B (proj1 A K)) as [b E].
    destruct (local_slope r 361 r x ltac:(rewrite Z.sub_diag;apply Z.divide_0_r) D) as [t T].
    destruct D as [u U]. rewrite T,U,E. exists (u*(b+19*t));ring. }
  split.
  - intro X. assert (K:(361|err r)).
    { apply (reversible _ _ _ D). apply (Z.divide_trans 361 6859);[exists 19;easy|easy]. }
    replace (err r) with (err x-(err x-err r)) by ring. apply Z.divide_sub_r;auto.
  - intro X. assert (K:(361|err r)) by (apply (Z.divide_trans 361 6859);[exists 19;easy|easy]).
    replace (err x) with ((err x-err r)+err r) by ring. apply Z.divide_add_r;auto.
Qed.
