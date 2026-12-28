From Stdlib Require Import ZArith Arith Lia List Bool.
Require Import Rounding TwoSigns.
Import ListNotations.
Open Scope Z_scope.

Definition mixed (x m:Z) (D:list Z) :=
  forall c:bool, exists j, In j D /\ bandLo m<=j<bandHi m /\ Z.testbit x j=c.
Definition fits (D:list Z) d := forall j, In j D -> j+2<=d.
Definition admits x d m := exists D, fits D d /\ mixed x m D.

Lemma low_moves m m' (low:m<=m') : bandLo m<=bandLo m'.
Proof.
  unfold bandLo. pose proof (Z.log2_le_mono _ _ low).
  apply Z.min_glb.
  - eapply Z.le_trans; [apply Z.le_min_l|lia].
  - eapply Z.le_trans; [apply Z.le_min_r|apply Z.div_le_mono;lia].
Qed.

Lemma high_moves m m' (low:m<=m') : bandHi m<=bandHi m'.
Proof.
  apply (Z.le_ind (fun i=>bandHi m<=bandHi i) _ m);[lia| |exact low].
  intros i above earlier. unfold bandHi in *.
  pose proof (Z.log2_succ_le i);lia.
Qed.

Lemma little m (late:64<=m) : 0<=bandLo m.
Proof.
  eapply Z.le_trans;[|exact (low_moves _ _ late)]. vm_compute;congruence.
Qed.

Lemma bit_same x j u (pos:0<=j) (small:0<u<2^j) (near:(2^(j+1)|x-u)) :
    Z.testbit x j=false.
Proof.
  pose proof (Z.testbit_mod_pow2 x (j+1) j ltac:(lia)) as get.
  assert (v:(j<?j+1)=true) by (apply Z.ltb_lt;lia). rewrite v in get. cbn [andb] in get.
  rewrite <-get. destruct near as [w eq].
  replace x with (u+w*2^(j+1)) by lia. rewrite Z.mod_add by (rewrite price_step by lia;lia).
  rewrite Z.mod_small by (rewrite price_step by lia;lia).
  apply Z.testbit_false;[lia|]. rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma bit_reflected x j u (pos:0<=j) (small:0<u<2^j) (near:(2^(j+1)|x+u)) :
    Z.testbit x j=true.
Proof.
  pose proof (Z.testbit_mod_pow2 x (j+1) j ltac:(lia)) as get.
  assert (v:(j<?j+1)=true) by (apply Z.ltb_lt;lia). rewrite v in get. cbn [andb] in get.
  rewrite <-get. destruct near as [w eq].
  replace x with ((2^(j+1)-u)+(w-1)*2^(j+1)) by nia.
  rewrite Z.mod_add by (rewrite price_step by lia;lia).
  rewrite Z.mod_small by (rewrite price_step by lia;lia).
  apply Z.testbit_true;[lia|]. rewrite price_step by lia.
  pose proof (Z.div_unique (2*2^j-u) (2^j) 1 (2^j-u) ltac:(lia) ltac:(lia)) as step.
  rewrite <-step. reflexivity.
Qed.

Theorem uniform x m d u (late:64<=m) (price:correctAt x d) (deep:1<=d)
    (small:0<u<2^bandLo m) (square:correctAt u (bandHi m+1)) :
    exists c, forall j, bandLo m<=j<bandHi m -> j+2<=d -> Z.testbit x j=c.
Proof.
  pose (p:=Z.min (d-1) (bandHi m)).
  assert (high:0<=bandHi m) by (unfold bandHi;pose proof (Z.log2_lt_lin m ltac:(lia));lia).
  assert (depth:0<=p) by (unfold p; lia).
  assert (both:correctAt x (p+1)).
  { eapply Z.divide_trans;[|exact price]. apply before;unfold p;lia. }
  assert (low:correctAt u (p+1)).
  { eapply Z.divide_trans;[|exact square]. apply before;unfold p;lia. }
  pose proof (little _ late) as lo.
  destruct (same_square x u p depth both low) as [near|near].
  - exists false. intros j in_band cap. apply (bit_same x j u);[lia| |].
    + split;[lia|]. eapply Z.lt_le_trans; [exact (proj2 small)|apply Z.pow_le_mono_r;lia].
    + eapply Z.divide_trans;[|exact near]. apply before;unfold p;lia.
  - exists true. intros j in_band cap. apply (bit_reflected x j u);[lia| |].
    + split;[lia|]. eapply Z.lt_le_trans; [exact (proj2 small)|apply Z.pow_le_mono_r;lia].
    + eapply Z.divide_trans;[|exact near]. apply before;unfold p;lia.
Qed.

Theorem full_mixed m x d D count y (given:loss_inputs count)
    (late:28<=m) (test:mirror m y) (deep:1<=d) (root:correctAt x d)
    (inside:fits D d) (both:64<=m -> mixed x m D) :
    full count m y.
Proof.
  destruct (classified count m y) as [yes|miss];[assumption|exfalso].
  destruct (proj2 (given m y late test miss)) as [large [u [size enough]]].
  destruct (uniform x m d u large root deep size enough) as [c same].
  destruct (both large (negb c)) as [j [member [window read]]].
  specialize (same j window (inside j member)).
  destruct c;cbn in read;congruence.
Qed.

Lemma ceiling x d m (enough:admits x d m) : bandLo m+3<=d.
Proof.
  destruct enough as [D [high both]].
  destruct (both true) as [i [id [[lo _] ib]]].
  destruct (both false) as [j [jd [[start _] jb]]].
  assert (i<>j) by (intro;subst;congruence).
  pose proof (high i id). pose proof (high j jd). lia.
Qed.
