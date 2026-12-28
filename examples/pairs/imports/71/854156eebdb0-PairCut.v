(* A fixed ratio between two counts cannot keep occurring forever.
   The proof uses only divided differences of the integer count polynomial. *)
From Stdlib Require Import ZArith Lia Arith List.
Require Import PolynomialRows.
Require ShortPrice RowScale.
Open Scope Z_scope.

Import ListNotations.
Lemma linear b c f : grade 1 1 b c f -> forall x, f x=b+x.
Proof.
  intros [B [_ H]] x. destruct (H 0) as [g [G E]].
  specialize (E x). rewrite (B eq_refl),(G x) in E. lia.
Qed.

(* If two such polynomials agree at k distinct integers, equality is
   global. The coefficient of degree k-1 determines the displacement. *)
Lemma rigid k b c f e i g q h (xs:list Z) :
  1<q -> grade k 1 b c f -> grade k 1 e i g ->
  NoDup xs -> (k<=length xs)%nat ->
  (forall x, In x xs -> f (q*x+h)=q^Z.of_nat k*g x) ->
  (forall x,f (q*x+h)=q^Z.of_nat k*g x) /\
  ((0<k)%nat -> b+Z.of_nat k*h=q*e).
Proof.
  revert b c f e i g xs. induction k;intros b c f e i g xs Q F G N L A.
  - split;[intro x;rewrite F,G;reflexivity|lia].
  - destruct xs as [|y ys];[cbn in L;lia|].
    inversion N as [|? ? NN NY];subst. cbn [length] in L.
    pose proof (A y (or_introl eq_refl)) as E.
    destruct (proj2 (proj2 F) (q*y+h)) as [u [U V]].
    destruct (proj2 (proj2 G) y) as [v [W T]].
    rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
    assert (R:forall x, In x ys -> u (q*x+h)=q^Z.of_nat k*v x).
    { intros x X. pose proof (A x (or_intror X)) as Z0.
      assert (Z1:x<>y) by (intro;subst;contradiction).
      apply (proj1 (Z.mul_cancel_l _ _ (q*(x-y)) ltac:(nia))).
      rewrite Nat2Z.inj_succ,Z.pow_succ_r in Z0 by lia.
      replace (q*(x-y)*(q^Z.of_nat k*v x)) with (q*q^Z.of_nat k*((x-y)*v x)) by ring.
      replace (q*(x-y)) with (q*x+h-(q*y+h)) by ring.
      rewrite <-V,<-T,E,Z0;ring. }
    destruct (IHk _ _ _ _ _ _ ys Q U W NY ltac:(lia) R) as [All Z1].
    assert (Full:forall x,f (q*x+h)=q^Z.of_nat (S k)*g x).
    { intro x. specialize (V (q*x+h)). rewrite E,All in V.
      rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
      replace (g x) with (g y+(x-y)*v x) by (specialize (T x);lia).
      replace (q*x+h-(q*y+h)) with (q*(x-y)) in V by ring.
      rewrite Z.mul_add_distr_l.
      replace (q*q^Z.of_nat k*((x-y)*v x)) with (q*(x-y)*(q^Z.of_nat k*v x)) by ring.
      lia. }
    split;[assumption|]. intro.
    destruct (Nat.eq_dec k 0) as [->|K].
    + specialize (Full 0). rewrite (linear _ _ _ F),(linear _ _ _ G) in Full.
      change (b+1*h=q*e). change (b+(q*0+h)=q^1*(e+0)) in Full. rewrite Z.pow_1_r in Full. nia.
    + specialize (Z1 ltac:(lia)). rewrite Nat2Z.inj_succ. nia.
Qed.

Lemma lead k : 2*leading k=Z.of_nat k*(3-Z.of_nat k).
Proof.
  unfold leading;induction k;[reflexivity|].
  cbn [u]. rewrite Nat2Z.inj_succ. nia.
Qed.
Lemma fac_pos k : 0<fact k.
Proof. induction k;[reflexivity|]. cbn [fact];apply Z.mul_pos_pos;lia. Qed.
Lemma positive_row k n : 0<=n -> 0<poly k n.
Proof.
  intro N. rewrite <- (Z2Nat.id n N),poly_eq.
  apply Z.mul_pos_pos;[apply fac_pos|].
  destruct k;cbn [RowScale.ways];try reflexivity.
  assert (Y: (RowScale.ways (Z.to_nat n) 0<=RowScale.ways (Z.to_nat n) k)%nat)
   by (apply RowScale.larger;lia).
  change (1<=RowScale.ways (Z.to_nat n) k)%nat in Y. lia.
Qed.

Lemma cut k q h xs : (2<=k)%nat -> 1<q -> Z.Even q -> NoDup xs ->
  (forall x,In x xs -> poly k (q*x+h)=q^Z.of_nat k * poly k x) ->
  (length xs < k)%nat.
Proof.
  intros K Q [r R] N A.
  destruct (le_lt_dec k (length xs)) as [L|L];[|exact L].
  destruct (rigid _ _ _ _ _ _ _ _ _ _ Q (monic k) (monic k) N L A) as [G E].
  specialize (E ltac:(lia)). pose proof (lead k) as F.
  set (d:=Z.of_nat k) in *.
  assert (M:2*h=(q-1)*(3-d)).
  { apply (proj1 (Z.mul_cancel_l _ _ d ltac:(unfold d;lia))).
    replace (d*((q-1)*(3-d))) with ((q-1)*(d*(3-d))) by ring.
    rewrite <-F. nia. }
  assert (J:Z.Even (d-3)).
  { exists (r*(d-3)+h). rewrite R in M. nia. }
  destruct J as [z Z0].
  assert (I:0<=z) by (unfold d in *;lia).
  specialize (G z). replace (q*z+h) with z in G by nia.
  pose proof (positive_row k z I) as P.
  pose proof (proj1 (Z.pow_gt_1 _ d Q) ltac:(unfold d;lia)) as H.
  exfalso. clear - G P H. nia.
Qed.

Lemma fall_bounds k x : Z.of_nat k<=x ->
  (x-Z.of_nat k)^Z.of_nat k <= falling k x <= x^Z.of_nat k.
Proof.
  induction k;[intro;split;reflexivity|].
  intro X. specialize (IHk ltac:(lia)). cbn [falling].
  rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
  pose proof (Z.pow_nonneg (x-Z.succ (Z.of_nat k)) (Z.of_nat k) ltac:(lia)).
  pose proof (Z.pow_le_mono_l (x-Z.succ (Z.of_nat k)) (x-Z.of_nat k) (Z.of_nat k) ltac:(lia) :
     (x-Z.succ (Z.of_nat k))^Z.of_nat k<=(x-Z.of_nat k)^Z.of_nat k).
  split;apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma bounds k x : Z.of_nat k <= x ->
   (x-Z.of_nat k)^Z.of_nat k <= poly k x <= (x+Z.of_nat k)^Z.of_nat k.
Proof.
  induction k;[intro;split;reflexivity|].
  intro H. specialize (IHk ltac:(lia)). pose proof (fall_bounds _ _ H) as F.
  cbn [poly]. split.
  - pose proof (Z.pow_nonneg (x-Z.of_nat k) (Z.of_nat k) ltac:(lia)). nia.
  - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
    rewrite Nat2Z.inj_succ,!Z.pow_succ_r in F by lia.
    replace ((x+Z.succ (Z.of_nat k))*(x+Z.succ (Z.of_nat k))^Z.of_nat k)
      with (x*(x+Z.succ (Z.of_nat k))^Z.of_nat k+
            Z.succ (Z.of_nat k)*(x+Z.succ (Z.of_nat k))^Z.of_nat k) by ring.
    apply Z.add_le_mono.
    + eapply Z.le_trans;[exact (proj2 F)|].
      apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
    + apply Z.mul_le_mono_nonneg_l;[lia|]. eapply Z.le_trans;[exact (proj2 IHk)|].
      apply Z.pow_le_mono_l;lia.
Qed.

Definition band k q := Z.of_nat k*(q+1).
Lemma displacement k x y q : (0<k)%nat -> 1<q ->
    Z.of_nat k<=x -> Z.of_nat k<=y ->
    poly k y=q^Z.of_nat k*poly k x -> -band k q<=y-q*x<=band k q.
Proof.
  intros K Q X Y Eq. pose proof (bounds k x X) as [A B].
  pose proof (bounds k y Y) as [C D]. rewrite Eq in C,D.
  assert (P:0<=q^Z.of_nat k) by (apply Z.pow_nonneg;lia).
  apply (Z.mul_le_mono_nonneg_l _ _ _ P) in A.
  apply (Z.mul_le_mono_nonneg_l _ _ _ P) in B.
  rewrite <-Z.pow_mul_l in A,B. unfold band. split.
  - destruct (Z_le_gt_dec (q*(x-Z.of_nat k)) (y+Z.of_nat k));[nia|].
    pose proof (Z.pow_lt_mono_l (y+Z.of_nat k) (q*(x-Z.of_nat k)) (Z.of_nat k)
         ltac:(lia) ltac:(lia)). lia.
  - destruct (Z_le_gt_dec (y-Z.of_nat k) (q*(x+Z.of_nat k)));[nia|].
    pose proof (Z.pow_lt_mono_l (q*(x+Z.of_nat k)) (y-Z.of_nat k) (Z.of_nat k)
         ltac:(lia) ltac:(nia)). lia.
Qed.

Lemma two_lists (p:Z->bool) xs :
    length xs = (length (filter p xs)+length (filter (fun x=>negb (p x)) xs))%nat.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [filter]. destruct (p x);cbn [negb length];lia.
Qed.

Lemma budget k q lo r xs :
  (2<=k)%nat -> 1<q -> Z.Even q -> NoDup xs ->
  (forall x, In x xs -> exists h,lo<=h<lo+Z.of_nat r /\
      poly k (q*x+h)=q^Z.of_nat k * poly k x) ->
  (length xs <= r*(k-1))%nat.
Proof.
  revert xs lo. induction r;intros xs lo K Q E N H.
  - destruct xs as [|u xs];[reflexivity|].
    destruct (H u (or_introl eq_refl)) as [b [B _]];lia.
  - set (p:=fun x=>Z.eqb (poly k (q*x+lo)) (q^Z.of_nat k * poly k x)).
    assert (T:(length (filter p xs)<k)%nat).
    { apply (cut k q lo _ K Q E (NoDup_filter _ N)).
      intros x X. rewrite filter_In in X. apply Z.eqb_eq;exact (proj2 X). }
    assert (U:(length (filter (fun x=>negb (p x)) xs)<=r*(k-1))%nat).
    { apply (IHr _ (lo+1) K Q E (NoDup_filter _ N)).
      intros x X. rewrite filter_In,Bool.negb_true_iff in X.
      destruct (H x (proj1 X)) as [h [A B]]. exists h;split;[|exact B].
      assert (h<>lo).
      { intro Y. subst h. destruct X as [_ X]. unfold p in X. apply Z.eqb_neq in X;contradiction. }
      lia. }
    rewrite (two_lists p xs),Nat.mul_succ_l. lia.
Qed.

Definition seats k q := (Z.to_nat (2*band k q+1)*(k-1))%nat.
Theorem finite_pairs k q xs :
  (2<=k)%nat -> 1<q -> Z.Even q -> NoDup xs ->
  (forall x, In x xs -> Z.of_nat k<=x /\ exists y, Z.of_nat k<=y /\
    poly k y=q^Z.of_nat k * poly k x) ->
   (length xs<=seats k q)%nat.
Proof.
  intros K Q E N H. unfold seats.
  apply (budget k q (-band k q) _ _ K Q E N).
  intros x X. destruct (H x X) as [L [y [U V]]].
  pose proof (displacement k x y q ltac:(lia) Q L U V) as G.
  exists (y-q*x). split;[lia|]. replace (q*x+(y-q*x)) with y by ring;assumption.
Qed.
