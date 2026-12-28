From Stdlib Require Import ZArith Arith Lia.
Require Import Rounding TwoSigns TwoDigits Schedule EndAt.
Open Scope Z_scope.

Lemma either_sign m y z (late:28<=m) (one:mirror m y) (other:mirror m z) :
    y=z \/ y+z=3*B m.
Proof.
  destruct one as [odd [[lo hi] sy]], other as [_ [[left right] sz]].
  rewrite price_ratio in hi,right by assumption.
  replace (m-5) with ((m-6)+1) in sy,sz by lia.
  destruct (same_square y z (m-6) ltac:(lia) sy sz) as [near|far].
  - left. fold (B m) in near. destruct near as [a eq].
    destruct (Z.lt_trichotomy a 0) as [neg|[zero|pos]];nia.
  - right. fold (B m) in far. destruct far as [a eq].
    assert (even:(2|B m)) by (unfold B;apply (before 1);lia).
    destruct odd as [w ew],even as [v ev].
    assert (a=3) by nia. nia.
Qed.

Theorem pair_data m (late:28<=m) :
   exists y z, y<>z /\ y+z=3*B m /\ forall x, mirror m x <-> (x=y \/ x=z).
Proof.
  destruct (pair_exists _ late) as [y [z [first [second [sum diff]]]]].
  exists y,z. split;[assumption|]. split;[assumption|].
  intros x. split.
  - intro hit. pose proof (either_sign _ _ _ late hit first). lia.
  - intros [eq|eq];subst;assumption.
Qed.

Definition address m y b := start m y+b.

Lemma odd_right m y (late:28<=m) (data:mirror m y) : Z.Odd (right m y).
Proof.
  destruct data as [[a odd] _].
  assert (even:(2|2^(m-3))) by (apply (before 1);lia).
  destruct even as [b eq]. exists (a+b); unfold right;lia.
Qed.

Lemma cannot_increase m n x y (odd:Z.Odd x) (large:28<=m)
    (same:2^m*x=2^n*y) : n<=m.
Proof.
  destruct (Z_le_gt_dec n m) as [ok|lt];[exact ok|].
  destruct (before (m+1) n ltac:(lia) ltac:(lia)) as [c step].
  rewrite price_step in step by lia.
  assert (own:x=2*c*y).
  { apply (Z.mul_reg_l _ _ (2^m) ltac:(pose proof (Z.pow_pos_nonneg 2 m ltac:(lia) ltac:(lia));lia)).
    rewrite same,step;ring. }
  destruct odd as [k eq]. replace (2*c*y) with (2*(c*y)) in own by ring;lia.
Qed.

Theorem unique m n y z b c (late:28<=m) (other:28<=n) (left:mirror m y)
    (pair:mirror n z) (low:0<=b<=1) (high:0<=c<=1)
    (eq:address m y b=address n z c) :
    m=n /\ y=z /\ b=c.
Proof.
  unfold address,start in eq.
  assert (a:(2|2^m*right m y)) by (apply Z.divide_mul_l,(before 1);lia).
  assert (d:(2|2^n*right n z)) by (apply Z.divide_mul_l,(before 1);lia).
  destruct a as [j ej],d as [k ek].
  assert (same:2^m*right m y=2^n*right n z) by lia.
  pose proof (cannot_increase _ _ _ _ (odd_right _ _ late left) late same).
  pose proof (cannot_increase _ _ _ _ (odd_right _ _ other pair) other (eq_sym same)).
  assert (id:m=n) by lia. subst n.
  apply Z.mul_reg_l in same. unfold right in same. split; [reflexivity|].
  split;[lia|lia]. pose proof (Z.pow_pos_nonneg 2 m ltac:(lia) ltac:(lia));lia.
Qed.
