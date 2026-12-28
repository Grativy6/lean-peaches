From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows OddCarry SlopeAt TwoChoice.
Open Scope Z_scope.

Definition block D p (j:nat) := D*p*p^Z.of_nat j.
Definition scale D p j := D*block D p j.
Definition fee D p := D*(D*p).
Definition due k y n := poly k n-fact k*y.
Definition advance k n j D p c := n+stride k j*(block D p j*c).
Definition ask k n j D p w y :=
   correct p (bits w*stride k j) (due k y n / scale D p j).
Definition move k n j D p w y :=
   advance k n j D p (select k n j y (ask k n j D p w y) p).

Lemma block_pos D p j : 0<D -> 0<p -> 0<block D p j.
Proof.
  intros. unfold block. apply Z.mul_pos_pos;[nia|apply Z.pow_pos_nonneg;lia].
Qed.
Lemma next_scale D p j : scale D p (S j)=scale D p j*p.
Proof.
  unfold scale,block;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma next_class k n j D p c :
   (D*p|n-Z.of_nat k) -> (D*p|advance k n j D p c-Z.of_nat k).
Proof.
  intro H. unfold advance.
  replace (n+stride k j*(block D p j*c)-Z.of_nat k) with
     ((n-Z.of_nat k)+stride k j*(block D p j*c)) by ring.
  apply Z.divide_add_r;[assumption|apply Z.divide_mul_r,Z.divide_mul_l,Z.divide_factor_l].
Qed.
Lemma odd_step k n j D p w y c :
   0<D -> 0<p -> dp (Z.of_nat k) k=D*bits w ->
   (D*p|n-Z.of_nat k) -> (scale D p j|due k y n) ->
   (p | due k y n / scale D p j + bits w * stride k j * c) ->
   (scale D p (S j)|due k y (advance k n j D p c)).
Proof.
  intros DD PP B X [e E] [t T].
  rewrite E,Z.div_mul in T by (unfold scale;pose proof (block_pos D p j DD PP);nia).
  destruct (dp_ok (Z.of_nat k) k _ _ _ X (next_class k n j D p c X)) as [r R].
  rewrite B in R.
  replace (advance k n j D p c-n) with (stride k j*(block D p j*c))
    in R by (unfold advance;ring).
  replace (due k y (advance k n j D p c)) with
    (due k y n+(poly k (advance k n j D p c)-poly k n)) by (unfold due;ring).
  rewrite R,E,next_scale. exists (t+stride k j*c*r).
  replace (stride k j*(block D p j*c)*(D*bits w+D*p*r)) with
    (scale D p j*(bits w*stride k j*c+p*(stride k j*c*r))) by (unfold scale;ring).
  replace (bits w*stride k j*c) with (t*p-e) by lia. ring.
Qed.

Lemma ask_ok k n j D p w y : 0<p -> Z.Odd p ->
  0<ask k n j D p w y<=p /\
  (p|due k y n / scale D p j + bits w*stride k j*ask k n j D p w y).
Proof.
  intros. apply correct_ok;auto. apply Z.coprime_mul_l;apply cop;assumption.
Qed.

Definition ready k D p y j n :=
   Z.of_nat k<n /\ (bits (Nat.log2 k)|n) /\ (bits j|count k n-y) /\
   (D*p|n-Z.of_nat k) /\ (scale D p j|due k y n).
Definition unitAt p j := bits j * p^Z.of_nat j.

Lemma step_ok k D p w y j n :
  (0<k)%nat -> 0<D -> 0<p -> Z.Odd D -> Z.Odd p ->
  dp (Z.of_nat k) k=D*bits w -> ready k D p y j n ->
  let u:=move k n j D p w y in
     ready k D p y (S j) u /\ n<u /\ (unitAt p j|u-n).
Proof.
  intros K DD PP OD OP B [N [A [L [V W]]]].
  destruct (ask_ok k n j D p w y PP OP) as [T I].
  unfold move;set (c:=ask k n j D p w y) in *.
  set (z:=select k n j y c p).
  assert (Alt:z=c \/ z=c+p) by (unfold z,select;destruct Z.eqb;auto).
  assert (Hi:0<z) by lia.
  assert (S0:0<stride k j) by apply positive.
  pose proof (block_pos _ _ j DD PP) as F.
  assert (G:n<advance k n j D p z) by
    (unfold advance;apply Z.lt_add_pos_r;apply Z.mul_pos_pos;auto;now apply Z.mul_pos_pos).
  split.
  - unfold ready. split;[lia|]. split.
    + unfold advance. apply Z.divide_add_r;[assumption|apply Z.divide_mul_l,raise_bits;lia].
    + split.
      * apply (choose k n j y (block D p j) c p K ltac:(lia) A L);auto.
        apply odd_times;[now apply odd_times|now apply odd_exp].
        lia.
      * split;[now apply next_class|].
        apply (odd_step k n j D p w y z DD PP B V W).
        destruct Alt as [->| ->];[exact I|].
        rewrite Z.mul_add_distr_l,Z.add_assoc. apply Z.divide_add_r;[exact I|apply Z.divide_factor_r].
  - split;[assumption|]. exists (bits (Nat.log2 k)*D*p*z).
    unfold advance,stride,unitAt,block. rewrite concat. ring.
Qed.

Lemma initial k D p w y n :
   dp (Z.of_nat k) k=D*bits w -> (fee D p|y-bits k) ->
   Z.of_nat k<n -> (bits (Nat.log2 k)|n) -> (D*p|n-Z.of_nat k) ->
   ready k D p y 0 n.
Proof.
  intros B [t Y] N A V. split;[assumption|]. split;[assumption|].
  split;[apply Z.divide_1_l|]. split;[assumption|].
  destruct (dp_ok (Z.of_nat k) k (D*p) (Z.of_nat k) n
     ltac:(rewrite Z.sub_diag;apply Z.divide_0_r) V) as [r R].
  destruct V as [s U]. rewrite B,U,initial_count in R.
  exists (s*(bits w+p*r)-fact k*t).
  unfold due. replace (poly k n) with
     (fact k*bits k+s*(D*p)*(D*bits w+D*p*r)) by lia.
  replace y with (bits k+t*fee D p) by lia.
  unfold scale,block,fee. rewrite Nat2Z.inj_0,Z.pow_0_r. ring.
Qed.
