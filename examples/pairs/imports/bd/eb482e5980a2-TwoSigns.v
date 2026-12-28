(* The two signs of the square test. All large integers use binary Z. *)
From Stdlib Require Import ZArith Lia Arith.
Require Import Rounding.
Open Scope Z_scope.

Definition A := 16368508691.
Definition B m := 2^(m-6).
Definition mirror m y :=
  Z.Odd y /\ B m<=y<2^(m-5) /\ correctAt y (m-5).
Definition right m y := 2^(m-3)+y.
Definition bandHi m := m-Z.log2 m.
Definition bandLo m := Z.min (m-58) ((2*m+7*Z.log2 m+17)/3).
Definition residue m y := right m y mod 2^bandHi m.
Definition select m y z :=
  if 2*residue m y <? 2^bandHi m then z else y.

Lemma before h k (low:0<=h) (le:h<=k) : (2^h|2^k).
Proof.
  replace k with ((k-h)+h) by lia.
  rewrite Z.pow_add_r by lia. apply Z.divide_factor_r.
Qed.
Lemma price_step q (lo:0<=q) : 2^(q+1)=2*2^q.
Proof. rewrite Z.pow_add_r by lia;ring. Qed.
Lemma price_ratio m (late:28<=m) : 2^(m-5)=2*B m.
Proof. unfold B. replace (m-5) with (m-6+1) by lia. apply price_step;lia. Qed.

Lemma shift m r (late:0<=m) :
 squareForm (r+2^(m+2))=squareForm r+2^(m+3)*(A*(r+2^(m+1))).
Proof.
  replace (m+3) with (m+2+1) by lia. rewrite price_step by lia.
  replace (m+2) with (m+1+1) by lia. rewrite (price_step (m+1)) by lia.
  unfold squareForm,A. ring.
Qed.

Lemma lift_any n (nonneg:0<=n) :
  exists u, Z.Odd u /\ 0<u<2^(n+2) /\ correctAt u (n+3).
Proof.
  replace n with (Z.of_nat (Z.to_nat n)) by lia.
  generalize (Z.to_nat n). intro t. induction t as [|t ih].
  - exists 1. split;[exists 0;reflexivity|]. split;[cbn;lia|].
    exists 2046069217; reflexivity.
  - destruct ih as [u [[v par] [[live low] [c eq]]]].
    rewrite Nat2Z.inj_succ.
    set (r:=Z.of_nat t) in *.
    replace (Z.succ r+2) with (r+3) by lia.
    replace (Z.succ r+3) with (r+3+1) by lia.
    assert (room:2^(r+3)=2*2^(r+2)).
    { replace (r+3) with (r+2+1) by lia;apply price_step;unfold r;lia. }
    destruct (Z.Even_or_Odd c) as [[b even]|[b odd]].
    + exists u. split;[exists v;exact par|]. split; [lia|].
      unfold correctAt. rewrite price_step by (unfold r;lia).
      exists b;rewrite eq,even;ring.
    + exists (u+2^(r+2)).
      assert (twice:2^(r+2)=2*2^(r+1)).
      { replace (r+2) with (r+1+1) by lia;apply price_step;unfold r;lia. }
      split;[exists (v+2^(r+1));lia|]. split;[lia|].
      unfold correctAt. rewrite shift,eq,(price_step (r+3)) by (unfold r;lia).
      assert (fixup:Z.Even (c+A*(u+2^(r+1)))).
      { rewrite odd,par,price_step by (unfold r;lia).
        exists (b+8184254346+A*(v+2^r)). unfold A;ring. }
      destruct fixup as [w hw]. exists w.
      replace (c*2^(r+3)+2^(r+3)*(A*(u+2^(r+1)))) with
        ((c+A*(u+2^(r+1)))*2^(r+3)) by ring.
      rewrite hw;ring.
Qed.

Theorem pair_exists m (late:28<=m) :
  exists y z, mirror m y /\ mirror m z /\ y+z=3*B m /\ y<>z.
Proof.
  destruct (lift_any (m-8) ltac:(lia)) as [u [[v odd] [[pos hi] paid]]].
  replace (m-8+2) with (m-6) in hi by lia. fold (B m) in hi.
  replace (m-8+3) with (m-5) in paid by lia.
  unfold correctAt in paid. rewrite price_ratio in paid by assumption.
  destruct paid as [c h].
  set (w:=2^(m-8)).
  assert (big:B m=4*w).
  { unfold B,w. replace (m-6) with ((m-8)+2) by lia.
    rewrite Z.pow_add_r by lia;ring. }
  exists (B m+u),(2*B m-u).
  assert (one:correctAt (B m+u) (m-5)).
  { unfold correctAt; rewrite price_ratio by assumption.
    exists (c+A*(u+2*w)).
    replace (squareForm (B m+u)) with
      (squareForm u+A*B m*(B m+2*u)) by (unfold squareForm,A;ring).
    rewrite h,big;ring. }
  assert (two:correctAt (2*B m-u) (m-5)).
  { unfold correctAt;rewrite price_ratio by assumption.
    exists (c+A*(2*B m-2*u)).
    replace (squareForm (2*B m-u)) with
      (squareForm u+A*(2*B m)*(2*B m-2*u)) by (unfold squareForm,A;ring).
    rewrite h;ring. }
  unfold mirror. rewrite price_ratio by assumption.
  split; [split;[exists (2*w+v);lia|auto with zarith]|].
  split;[split;[exists (B m-v-1);lia|auto with zarith]|]. split;lia.
Qed.

Lemma detected x k (kpos:1<=k) (sq:correctAt x k) : Z.Odd x.
Proof.
  destruct (Z.Even_or_Odd x) as [[v eq]|];[|assumption].
  destruct (Z.divide_trans _ _ _ (before 1 k ltac:(lia) kpos) sq) as [c h].
  change (squareForm x=c*2) in h. unfold squareForm in h. rewrite eq in h.
  replace (16368508691*(2*v)*(2*v)+45045) with
    (2*(32737017382*v^2+22522)+1) in h by ring;lia.
Qed.

Lemma same_square x y n (lo:0<=n) (first:correctAt x (n+1))
   (second:correctAt y (n+1)) : (2^n|x-y) \/ (2^n|x+y).
Proof.
  destruct (detected x (n+1) ltac:(lia) first) as [r xr].
  destruct (detected y (n+1) ltac:(lia) second) as [s ys].
  assert (prod:(2^(n+1)|(x-y)*(x+y))).
  { apply (proj1 (odd_cancel (n+1) A _ ltac:(lia) ltac:(exists 8184254345;reflexivity))).
    replace (A*((x-y)*(x+y))) with (squareForm x-squareForm y) by (unfold A,squareForm;ring).
    apply Z.divide_sub_r;assumption. }
  rewrite price_step in prod by assumption.
  destruct (Z.Even_or_Odd (r-s)) as [[v ev]|od].
  - left. apply (proj1 (odd_cancel n (r+s+1) _ lo ltac:(exists (v+s);lia))).
    apply (proj1 (Z.mul_divide_cancel_l _ _ 2 ltac:(lia))).
    replace (2*((r+s+1)*(x-y))) with ((x-y)*(x+y)) by (rewrite xr,ys;ring).
    assumption.
  - right. apply (proj1 (odd_cancel n (r-s) _ lo od)).
    apply (proj1 (Z.mul_divide_cancel_l _ _ 2 ltac:(lia))).
    rewrite Z.mul_assoc.
    replace (2*(r-s)) with (x-y) by lia. assumption.
Qed.

(* Two consequences of the original root analysis, before the digit test.
   The first is the strict remainder inequality. The second is the small
   square witness. Neither postulates a full root count at either sign. *)
Definition start m y := 2^m*right m y.
Definition full (count:Z->Z) m y :=
  count (start m y)=start m y /\ count (start m y+1)=start m y+1.
Definition loss_inputs count :=
  forall m y, 28<=m -> mirror m y -> ~full count m y ->
    (6<=Z.log2 m /\ 0<residue m y /\ 2*residue m y<2^bandHi m) /\
    (64<=m /\ exists u, 0<u<2^bandLo m /\ correctAt u (bandHi m+1)).

Lemma classified count m y : full count m y \/ ~full count m y.
Proof.
  unfold full. destruct (Z.eq_dec (count (start m y)) (start m y));
    destruct (Z.eq_dec (count (start m y+1)) (start m y+1));tauto.
Qed.

Lemma remainder count m y (given:loss_inputs count)
    (late:28<=m) (signed:mirror m y) (miss:~full count m y) :
    6<=Z.log2 m /\ 0<residue m y /\ 2*residue m y<2^bandHi m.
Proof. exact (proj1 (given m y late signed miss)). Qed.

Lemma reflected m y z (late:28<=m) (hi:6<=Z.log2 m)
    (align:y+z=3*B m) : (2^bandHi m|right m y+right m z).
Proof.
  assert (low:0<=bandHi m) by (unfold bandHi;pose proof (Z.log2_lt_lin m ltac:(lia));lia).
  unfold right. replace (2^(m-3)+y+(2^(m-3)+z)) with
    (2^(m-3)+2^(m-3)+3*B m) by lia.
  apply Z.divide_add_r.
  - apply Z.divide_add_r;apply before;unfold bandHi in *;lia.
  - apply Z.divide_mul_r. unfold B. apply before;unfold bandHi in *;lia.
Qed.

Theorem named count m y z (given:loss_inputs count) (late:28<=m)
    (left:mirror m y) (other:mirror m z) (align:y+z=3*B m) :
    full count m (select m y z).
Proof.
  unfold select. destruct (2*residue m y <? 2^bandHi m) eqn:low.
  - apply Z.ltb_lt in low. destruct (classified count m z) as [ok|miss];[assumption|].
    destruct (remainder count _ _ given late other miss) as [hi [positive tiny]].
    pose proof (reflected m y z late hi align) as total.
    assert (pos:0<2^bandHi m) by (apply Z.pow_pos_nonneg;
      pose proof (Z.log2_lt_lin m ltac:(lia));unfold bandHi;lia).
    apply Z.mod_divide in total;[|lia].
    rewrite Zplus_mod in total. unfold residue in *.
    pose proof (Z.mod_pos_bound (right m y) _ pos).
    rewrite Z.mod_small in total by lia. exfalso;lia.
  - apply Z.ltb_ge in low. destruct (classified count m y) as [ok|miss];[assumption|].
    pose proof (remainder count _ _ given late left miss). exfalso;lia.
Qed.

Theorem pair_full count m y z (given:loss_inputs count) (late:28<=m)
    (left:mirror m y) (other:mirror m z) (align:y+z=3*B m) :
    full count m y \/ full count m z.
Proof.
  pose proof (named _ _ _ _ given late left other align) as chosen.
  unfold select in chosen. destruct (2*residue m y <? 2^bandHi m);tauto.
Qed.
