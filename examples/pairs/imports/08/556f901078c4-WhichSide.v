(* Shift and divide arguments adapted from #102. Integer division
   reads a window low end first, including its starting bit. *)
From Stdlib Require Import ZArith Arith Lia.
Require Import PolynomialRows HeightSteps SignedFits.
Open Scope Z_scope.

Lemma scaled_floor a d (pa:0<=a) (pd:0<d) :
    Z.sqrt (a*d^2)/d=Z.sqrt a.
Proof.
  pose proof (Z.sqrt_spec a pa) as top.
  pose proof (Z.sqrt_spec (a*d^2) ltac:(nia)) as both.
  cbn zeta in *. unfold Z.succ in *.
  set (w:=Z.sqrt a) in *. set (v:=Z.sqrt (a*d^2)) in *.
  assert (pw:0<=w) by (apply Z.sqrt_nonneg).
  assert (pv:0<=v) by (apply Z.sqrt_nonneg).
  assert (lo:d*w<=v).
  { pose proof (Z.mul_le_mono_nonneg_l _ _ (d^2) ltac:(nia) (proj1 top)) as small.
    assert (le:(d*w)^2<(v+1)^2) by nia.
    apply (proj2 (Z.pow_lt_mono_l_iff (d*w) (v+1) 2 ltac:(nia) ltac:(nia) ltac:(lia))) in le;lia. }
  assert (hi:v<d*(w+1)).
  { pose proof (proj1 (Z.mul_lt_mono_pos_l (d^2) _ _ ltac:(nia)) (proj2 top)) as big.
    apply (proj2 (Z.pow_lt_mono_l_iff v (d*(w+1)) 2 pv ltac:(nia) ltac:(lia)));nia. }
  apply Z.le_antisymm.
  - pose proof (Z.div_lt_upper_bound _ _ _ pd hi);lia.
  - apply Z.div_le_lower_bound;assumption.
Qed.

Theorem drop k j t i (pt:0<=t) (pi:0<=i) :
    word k j (t+i)/2^i=word k j t.
Proof.
  unfold word. rewrite Z.pow_add_r,Z.pow_mul_l,Z.mul_assoc by lia.
  apply scaled_floor.
  - apply Z.mul_nonneg_nonneg;[|apply Z.pow_nonneg,Z.pow_nonneg;lia].
    apply Z.mul_nonneg_nonneg;[|apply Z.pow_nonneg;lia].
    pose proof (positive (3*k)). pose proof (fact_pos k). nia.
  - apply Z.pow_pos_nonneg;lia.
Qed.

Theorem parity k j s (pj:0<=j) (ps:0<=s) :
    word k (j+2*s) 64=word k j (s+64).
Proof.
  unfold word. rewrite !Z.pow_add_r by lia.
  rewrite (Z.mul_comm 2 s),Z.pow_mul_r by lia.
  f_equal;ring.
Qed.

Definition run x i h := (2^h|x/2^i+1).
Definition report x h i e :=
  0<=h /\ 0<=i /\ run x i h /\ (forall j,0<=j -> ~run x j (h+1)) /\
  (x+1) mod 2^(e+1)=2^e.

Lemma shorter x i h j (nn:0<=j<=h) (block:run x i h) : run x i j.
Proof.
  unfold run in *. eapply Z.divide_trans;[|exact block].
  replace h with (h-j+j) by lia. rewrite Z.pow_add_r by lia;apply Z.divide_factor_r.
Qed.

Lemma shift x i d (enough:0<=i<=d) (block:(2^d|x+1)) :
    (2^(d-i)|x/2^i+1).
Proof.
  destruct block as [z eq].
  replace d with (i+(d-i)) in eq at 1 by lia. rewrite Z.pow_add_r in eq by lia.
  assert (pos:0<2^i) by (apply Z.pow_pos_nonneg;lia).
  assert (place:z*2^(d-i)-1=x/2^i).
  { apply (Z.div_unique _ _ _ (2^i-1));[left;lia|nia]. }
  exists z;lia.
Qed.

Lemma combine x i d e (a:0<=i) (b:0<=d) (c:0<=e)
    (left:run x i d) (right:run x (i+d) e) : run x i (d+e).
Proof.
  unfold run in *. rewrite Z.pow_add_r,<-Z.div_div in right by
    (try lia;pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) a);pose proof (Z.pow_pos_nonneg 2 d ltac:(lia) b);lia).
  set (y:=x/2^i) in *.
  destruct left as [z eq].
  assert (pos:0<2^d) by (apply Z.pow_pos_nonneg;lia).
  assert (place:z-1=y/2^d) by (apply (Z.div_unique _ _ _ (2^d-1));[left;lia|nia]).
  destruct right as [p paid].
  replace z with (p*2^e) in eq by lia.
  exists p. rewrite Z.pow_add_r by lia. rewrite eq;ring.
Qed.

Theorem outside k j s p l h a e
    (nonneg:0<=p /\ 0<=s /\ 0<=e) (good:report (word k j p) h a e)
    (short:h<l) (low:(2^l|word k j s+1)) : p+l<=s+e.
Proof.
  destruct good as [hh [_ [_ [limit end0]]]].
  destruct (Z_le_gt_dec s p) as [le|gt].
  - exfalso. apply (limit (p-s) ltac:(lia)).
    apply (shorter _ _ l (h+1) ltac:(lia)). unfold run.
    pose proof (drop k j s (p-s) ltac:(lia) ltac:(lia)) as eq.
    replace (s+(p-s)) with p in eq by lia. rewrite eq;assumption.
  - destruct (Z_le_gt_dec (p+l) (s+e));[assumption|exfalso].
    pose proof (shift _ (s-p) l ltac:(lia) low) as keep.
    pose proof (drop k j p (s-p) ltac:(lia) ltac:(lia)) as eq.
    replace (p+(s-p)) with s in eq by lia. rewrite eq in keep.
    assert (zero:(2^(e+1)|word k j p+1)).
    { eapply Z.divide_trans;[|exact keep].
      replace (l-(s-p)) with (l-(s-p)-(e+1)+(e+1)) by lia.
      rewrite (Z.pow_add_r 2 (l-(s-p)-(e+1)) (e+1)) by lia. apply Z.divide_factor_r. }
    apply Z.mod_divide in zero;[|pose proof (Z.pow_pos_nonneg 2 (e+1) ltac:(lia) ltac:(lia));lia].
    pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)). lia.
Qed.

Definition digits m := Z.of_nat m*2^25+64.
Definition test m j c s d :=
   c<=s /\ s+d<=digits m /\ run (word (2*m) j (digits m)) (digits m-(s+d)) (c+d).
Definition everywhere m j c d := forall s,0<=s -> ~test m j c s d.

Theorem sharp m j h a e c d (pc:0<=c) (pd:0<=d)
    (ok:report (word (2*m) j (digits m)) h a e)
    (fits:a+h<=digits m) : everywhere m j c d <-> h<c+d.
Proof.
  destruct ok as [pos [live [yes [no _]]]].
  split.
  - intro rule. destruct (Z_lt_ge_dec h (c+d));[assumption|exfalso].
    apply (rule (digits m-(a+d)) ltac:(lia)).
    unfold test. split;[lia|split;[lia|]].
    replace (digits m-(digits m-(a+d)+d)) with a by lia. eapply shorter;[|exact yes];lia.
  - intros hi s _ [_ [paid hit]].
    eapply no;[|eapply shorter;[|exact hit]];lia.
Qed.
