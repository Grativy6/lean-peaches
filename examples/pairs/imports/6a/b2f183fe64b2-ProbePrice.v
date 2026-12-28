(* One evaluation suffices if we first stop at the last even index.
   The trial polynomial can be any fit, at any positive scale. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import SeriesHead CenteredPairs PrefixCost.
Open Scope Z_scope.

Lemma sq_eq f g m : f O<>0 -> f O=g O -> prefix m (sq f) (sq g) -> prefix m f g.
Proof.
  intros A B C n. induction n using lt_wf_ind. intro L.
  pose proof (square_step n f g one ltac:(intros;apply H;lia)) as T.
  rewrite !id1,C,B in T by lia.
  change (sq g n-sq g n=(f n-g n)*(g O+g O)*1) in T.
  assert ((f n-g n)*(g O+g O)=0) by lia. apply Z.mul_eq_0 in H0. lia.
Qed.

Lemma scale_sq f r i : sq (scale r f) i=r*r*sq f i.
Proof. unfold sq. rewrite scaled,comm,scaled;ring. Qed.

Theorem clears p f t s r h :
  0<t -> 0<s -> model p r t f -> (h<=r)%nat ->
  (accepts p h s <-> forall i,(i<=h)%nat -> (t | s*f i)).
Proof.
  intros T S0 [F V] U. split.
  - intros [g [G W]].
    assert (K:prefix h (scale s f) (scale t g)).
    { apply sq_eq;[unfold scale;rewrite F;nia|unfold scale;rewrite F,G;ring|].
      intros j J. rewrite !scale_sq,V,W by lia. ring. }
    intros i I. exists (g i). specialize (K i I). unfold scale in K. lia || nia.
  - intro E. set (g:=fun i=>s*f i/t).
    assert (Y:prefix h (scale t g) (scale s f)).
    { intros j J. unfold scale,g. symmetry. apply (proj2 (Z.div_exact _ t ltac:(lia))).
      apply Z.mod_divide;[lia|now apply E]. }
    exists g. split.
    + specialize (Y O ltac:(lia)). unfold scale in Y. rewrite F in Y. nia.
    + intros i I. apply (proj1 (Z.mul_cancel_l _ _ (t*t) ltac:(nia))).
      rewrite <-scale_sq.
      assert (C:sq (scale t g) i=sq (scale s f) i).
      { apply head_eq;intros;apply Y;lia. }
      rewrite C,scale_sq,V by lia. ring.
Qed.

Definition index (r:nat) := (r-r mod 2)%nat.
Fixpoint eval (f:seq) (x:Z) (r:nat) :=
   match r with O=>f O | S i=>x*eval f x i+f (S i) end.
Lemma pays_value t s f x h : (forall i,(i<=h)%nat -> (t|s*f i)) ->
    (t|s*eval f x h).
Proof.
  induction h;intro H;[now apply H|].
  destruct (IHh ltac:(intros;apply H;lia)) as [a A], (H (S h) (Nat.le_refl _)) as [b B].
  exists (x*a+b). cbn [eval].
  replace (s*(x*eval f x h+f (S h))) with (x*(s*eval f x h)+s*f (S h)) by ring.
  rewrite A,B;ring.
Qed.

Definition fee m r := if Nat.eqb (m mod 2) 0 then 1 else part r.
Lemma price_nat m r : Z.of_nat (cost m r)=fee m r.
Proof. unfold cost,fee;destruct (Nat.eqb _ _);[easy|rewrite Nat2Z.inj_pow;easy]. Qed.
Lemma charge m r s : 0<s -> (accepts (coeff m) r s <-> (fee m r|s)).
Proof.
  intro H. pose proof (any_prefix m r (Z.to_nat s) ltac:(lia)) as Q.
  rewrite <-cast,price_nat,Z2Nat.id in Q by lia;easy.
Qed.

Lemma previous r : (0<index r)%nat -> (2*part (Nat.pred (index r))|part r).
Proof.
  intro E. pose proof (Nat.div_mod r 2 ltac:(lia)) as X.
  pose proof (Nat.mod_upper_bound r 2 ltac:(lia)) as Y.
  remember (index r) as e. destruct e as [|i];[lia|].
  unfold index in Heqe. assert (V:Z.of_nat (S i)=2*Z.of_nat (r/2)%nat) by lia.
  pose proof (inclusion (S i) r ltac:(lia)) as [u U].
  cbn [fac] in U. destruct (factor i) as [z K],(factor r) as [b B].
  change (2*pow (depth (fac i)) | part r). rewrite <-twice.
  apply (odd_unit _ b). replace ((2*b+1)*part r) with (fac r) by (rewrite B at 1;ring).
  rewrite twice. fold (part i). rewrite U,K,V. exists (u*Z.of_nat (r/2)%nat*(2*z+1)). ring.
Qed.

(* If twice the proposed scale already works, the proposed scale
   pays for everything before the last even slot. One value then isolates it. *)
Lemma backward m r t f x s :
  (m mod 2=1)%nat -> (0<index r)%nat ->
  0<t -> model (coeff m) r t f -> 0<s ->
  (t|s*eval f x (index r)) -> accepts (coeff m) r (2*s) ->
  accepts (coeff m) (index r) s.
Proof.
  intros M H T F S0 V A.
  apply (proj1 (charge m r (2*s) ltac:(nia))) in A.
  unfold fee in A. rewrite M in A. change (part r|2*s) in A.
  pose proof (Z.divide_trans _ _ _ (previous _ H) A) as D.
  assert (B:accepts (coeff m) (Nat.pred (index r)) s).
  { apply (charge _ _ _ S0). unfold fee. rewrite M. cbn [Nat.eqb].
    destruct D as [j J]. exists j. lia || nia. }
  assert (L:(index r<=r)%nat) by (unfold index;lia).
  pose proof (proj1 (clears (coeff m) f t s r (Nat.pred (index r)) T S0 F ltac:(apply Nat.le_trans with (m:=index r);lia)) B) as K.
  apply (proj2 (clears _ _ _ _ _ _ T S0 F L)).
  destruct (index r) as [|i];[lia|].
  intros j J. destruct (Nat.eq_dec j (S i)) as [->|W];[|apply K;lia].
  destruct (pays_value _ _ _ x i K) as [a P],V as [b Q]. cbn [eval] in Q.
  exists (b-x*a).
  replace (s*f (S i)) with (s*(x*eval f x i+f (S i))-x*(s*eval f x i)) by ring.
  rewrite P,Q;ring.
Qed.

Lemma same_end r : (part r|part (index r)).
Proof.
  pose proof (Nat.div_mod r 2 ltac:(lia)). pose proof (Nat.mod_upper_bound r 2 ltac:(lia)).
  destruct (Nat.eq_dec (r mod 2) 0) as [U|U].
  - unfold index. rewrite U,Nat.sub_0_r. apply Z.divide_refl.
  - assert (J:r=S (index r)) by (unfold index;lia).
    destruct (factor r) as [a A],(factor (index r)) as [b B].
    unfold part at 1.
    apply (odd_unit _ b). apply (odd_unit _ (Z.of_nat (r/2)%nat)).
    fold (part r). exists (2*a+1).
    replace ((2*b+1)*part (index r)) with (fac (index r)) by (rewrite B at 1;ring).
    replace ((2*a+1)*part r) with (fac r) by (rewrite A at 1;ring).
    replace (2*Z.of_nat (r/2)%nat+1) with (Z.of_nat r) by lia.
    rewrite J at 1 3. easy.
Qed.

Theorem sample m r t f x s :
  0<t -> model (coeff m) r t f -> 0<s ->
  ((t|s*eval f x (index r)) <-> accepts (coeff m) r s).
Proof.
  intros T F S0. split.
  - intro V. destruct (Nat.eq_dec (m mod 2) 0) as [E|E].
    { apply (charge _ _ _ S0). unfold fee. rewrite E;apply Z.divide_1_l. }
    assert (M:(m mod 2=1)%nat) by (pose proof (Nat.mod_upper_bound m 2 ltac:(lia));lia).
    assert (D:forall j,accepts (coeff m) r (pow j*s) -> accepts (coeff m) r s).
    { intro j. induction j;intro H.
      - change (accepts (coeff m) r (1*s)) in H. now rewrite Z.mul_1_l in H.
      - apply IHj. rewrite twice,<-Z.mul_assoc in H.
        pose proof (pos j) as P. assert (PS:0<pow j*s) by nia.
        assert (smaller:accepts (coeff m) (index r) (pow j*s)).
        { destruct (Nat.eq_dec (index r) 0) as [Z|Z].
          - rewrite Z. exists (fun _=>pow j*s). split;[easy|].
            intros i I. replace i with O by lia. unfold sq. rewrite zero,first;ring.
          - refine (backward m r t f x _ M ltac:(lia) T F PS _ H).
            rewrite <-Z.mul_assoc. now apply Z.divide_mul_r. }
        apply (charge _ _ _ PS) in smaller. apply (charge _ _ _ PS).
        unfold fee in *. rewrite M in smaller |- *. apply (Z.divide_trans _ _ _ (same_end r) smaller). }
    apply (D (depth (fac r))). apply (charge _ _ _ (Z.mul_pos_pos _ _ (pos _) S0)).
    unfold fee. rewrite M. apply Z.divide_factor_l.
  - intro H. apply (pays_value t s f).
    pose proof (proj1 (clears _ _ _ _ _ _ T S0 F (Nat.le_refl r)) H) as D.
    intros i I. apply D;unfold index in I;lia.
Qed.
