(* A positive constant clearing an integer polynomial identity can be
   cancelled after monic reduction. One sufficiently large integer input
   distinguishes two reduced lists with different coefficients. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import LiftBits WordRows LocalSamples Denominators IntegerForms.
Import ListNotations.
Open Scope Z_scope.

Fixpoint height (p:pol) : Z :=
  match p with []=>0 | a::s=>Z.abs a+height s end.

Lemma height_nonneg p : 0<=height p.
Proof. induction p;cbn [height];[lia|pose proof (Z.abs_nonneg a);lia]. Qed.

Lemma squeeze m n (pos:0<m) (dv:(m|n)) (tiny:Z.abs n<m) : n=0.
Proof.
  destruct (Z.eq_dec n 0);[assumption|]. apply (proj2 (Z.divide_abs_r _ _)) in dv.
  pose proof (Z.divide_pos_le m (Z.abs n) ltac:(lia) dv);lia.
Qed.

Lemma digits p q x (len:length p=length q) (large:height p+height q<x)
    (eq:val p x=val q x) : p=q.
Proof.
  revert q len large eq. induction p as [|a p ih];intros [|b q] len l e;
    cbn [length] in len;try discriminate;[reflexivity|].
  cbn [height] in l. rewrite !ev_cons in e.
  pose proof (height_nonneg p). pose proof (height_nonneg q).
  pose proof (Z.abs_nonneg a). pose proof (Z.abs_nonneg b).
  assert (small:Z.abs (a-b)<x) by lia.
  assert (dv:(x|a-b)) by (exists (val q x-val p x);nia).
  pose proof (squeeze x _ ltac:(lia) dv small) as z.
  assert (a=b) by lia. subst b. f_equal. apply ih;try lia.
  apply (Z.mul_reg_l _ _ x);lia.
Qed.

Lemma estimate n p x (len:(length p<=S n)%nat) (pos:1<=x) :
    Z.abs (val p x)<=height p*x^Z.of_nat n.
Proof.
  revert p len. induction n as [|n ih];intros [|a p] lim;
    try (rewrite ev_nil;cbn [height];rewrite Z.mul_0_l;lia).
  - destruct p;[rewrite ev_const;cbn [height];change (Z.of_nat O) with 0;rewrite Z.pow_0_r;lia|].
    cbn in lim;lia.
  - cbn [length] in lim. specialize (ih p ltac:(lia)).
    cbn [height]. rewrite ev_cons.
    eapply Z.le_trans;[apply Z.abs_triangle|]. rewrite Z.abs_mul,(Z.abs_eq x) by lia.
    pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) ih).
    assert (one:1<=x^Z.of_nat (S n)) by
      (pose proof (Z.pow_pos_nonneg x (Z.of_nat (S n)) ltac:(lia) ltac:(lia));lia).
    pose proof (Z.mul_le_mono_nonneg_l _ _ (Z.abs a) ltac:(lia) one).
    rewrite Nat2Z.inj_succ,Z.pow_succ_r in * by lia. nia.
Qed.

Definition shadow f p q :=
  exists c:Z,0<c /\ forall x,(val (mon f) x | c*(val p x-val q x)).

Lemma short_zero f p c (pos:0<c) (hi:(length p<=length f)%nat)
    (nonempty:(0<length f)%nat)
    (obs:forall x,(val (mon f) x|c*val p x)) x
    (big:height f+c*height p<x) : val p x=0.
Proof.
  pose proof (height_nonneg f) as hf. pose proof (height_nonneg p) as hp.
  assert (px:1<=x) by nia.
  set (n:=Nat.pred (length f)).
  assert (size:length f=S n) by (unfold n;lia).
  pose proof (estimate n p x ltac:(lia) px) as upper.
  pose proof (estimate n f x ltac:(lia) px) as lower.
  assert (u:0<x^Z.of_nat n) by (apply Z.pow_pos_nonneg;lia).
  assert (small:Z.abs (c*val p x)<val (mon f) x).
  { unfold mon. rewrite ev_end,size,Nat2Z.inj_succ,Z.pow_succ_r by lia.
    rewrite Z.abs_mul,(Z.abs_eq c) by lia.
    assert (g:(height f+c*height p)*x^Z.of_nat n<x*x^Z.of_nat n) by
      (apply Z.mul_lt_mono_pos_r;assumption).
    pose proof (Z.mul_le_mono_nonneg_l _ _ c ltac:(lia) upper).
    apply Z.abs_le in lower. nia. }
  assert (p0:0<val (mon f) x) by lia.
  pose proof (squeeze _ _ p0 (obs x) small). nia.
Qed.

Lemma unique f p q (pos:(0<length f)%nat) (hp:length p=length f)
    (hq:length q=length f) (lemma0:shadow f p q) : p=q.
Proof.
  destruct lemma0 as [c [hc t]].
  set (x:=height f+c*height (minus p q)+height p+height q+1).
  assert (a:(length (minus p q)<=length f)%nat) by
    (unfold minus,times;rewrite len_add,length_map;lia).
  assert (mult:forall z,(val (mon f) z|c*val (minus p q) z)) by
    (intro z;rewrite ev_minus;apply t).
  pose proof (height_nonneg (minus p q)). pose proof (height_nonneg f).
  pose proof (height_nonneg p). pose proof (height_nonneg q).
  pose proof (short_zero _ _ _ hc a pos mult x ltac:(unfold x;lia)) as e.
  rewrite ev_minus in e. apply (digits _ _ x);lia.
Qed.

Theorem canonical f p q (pos:(0<length f)%nat) (e:shadow f p q) : red f p=red f q.
Proof.
  apply (unique _ _ _ pos (length_red _ _ pos) (length_red _ _ pos)).
  destruct e as [c [hc h]]. exists c. split;[exact hc|]. intro z.
  replace (c*(val (red f p) z-val (red f q) z)) with
      (c*(val p z-val q z)+c*(val (red f p) z-val p z)-c*(val (red f q) z-val q z)) by ring.
  apply Z.divide_sub_r;[apply Z.divide_add_r;[apply h|]|];
    apply Z.divide_mul_r;now apply reduced.
Qed.

Theorem from_reduction f p q (pos:(0<length f)%nat) (e:red f p=red f q) z :
    (val (mon f) z|val p z-val q z).
Proof.
  pose proof (reduced f p z pos) as a. rewrite e in a.
  replace (val p z-val q z) with
     ((val (red f q) z-val q z)-(val (red f q) z-val p z)) by ring.
  apply Z.divide_sub_r;[apply reduced,pos|assumption].
Qed.

Definition pair f p q t := 0<=t /\ red f (mulp p q)=red f [2^t].
Lemma pair_ok f p q t (pos:(0<length f)%nat) (h:pair f p q t) z :
    (val (mon f) z|val p z*val q z-2^t).
Proof.
  pose proof (from_reduction _ _ _ pos (proj2 h) z) as e.
  rewrite ev_mul,ev_const in e;exact e.
Qed.
