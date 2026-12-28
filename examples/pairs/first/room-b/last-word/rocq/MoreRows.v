(* For a whole-number ending and any prescribed height, manufacture
   a false positive with exactly that binary depth, as far away as wanted. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Import CountGate PolynomialRows SplitRows PolynomialJump ZeroLabels ActualBytes WhichBits.
Require FlatRoster RowScale.
Import ListNotations.
Open Scope Z_scope.

Definition at_depth (d:nat) (x:Z) := (bits d|x) /\ ~(bits (S d)|x).

Lemma combine d w z y (v:(bits d|z)) (p:(bits w|y)) : (bits (d+w)|z*y).
Proof.
  destruct v as [a h]. destruct p as [b e]. rewrite concat. exists (a*b);rewrite h,e;ring.
Qed.

Lemma advance k z n q T (near:(bits 20|z-n)) (der:~(bits 20|slope k z z))
    (room:(40<=q)%nat) (nonneg:0<=n) (pos:0<=T) :
    exists y, T<y /\ (bits 20|z-y) /\ at_depth q (poly k y-poly k n).
Proof.
  set (d:=depth (slope k z z)).
  destruct (far _ _ der) as [nz hi]. fold d in hi.
  set (b:=(q-d)%nat).
  set (u:=2*T+1).
  set (y:=n+bits b*u).
  assert (dy:y-n=bits b*u) by (unfold y;lia).
  assert (move:(bits 20|z-y)).
  { replace (z-y) with (z-n-bits b*u) by (unfold y;ring).
    apply Z.divide_sub_r;[exact near|apply Z.divide_mul_l,raise_bits;unfold b;lia]. }
  exists y;split;[unfold y,u;pose proof (positive b);nia|split;[assumption|]].
  pose proof (proj2 (constant k _ z n y near move)) as same.
  apply (lower (S d) 20 _ ltac:(lia)) in same.
  destruct (extract _ nz) as [r hr]. fold d in hr.
  destruct same as [a ha]. rewrite twice in ha.
  assert (ratio:slope k n y=bits d*(2*(r-a)+1)) by nia.
  rewrite (proj2 (divided k n y)),dy,ratio.
  assert (eq:bits q=bits d*bits b)
    by (rewrite <- concat;replace (d+b)%nat with q by (unfold b;lia);reflexivity).
  split.
  - exists ((2*(r-a)+1)*u). rewrite eq;ring.
  - intros [p bad]. rewrite twice,eq in bad.
    assert (no:(2*(r-a)+1)*u=p*2).
    { apply (proj1 (Z.mul_cancel_l _ _ (bits d*bits b) ltac:(rewrite <-eq;apply nonzero))).
      replace (bits d*bits b*((2*(r-a)+1)*u)) with (bits d*(2*(r-a)+1)*(bits b*u)) by ring.
      rewrite bad;ring. }
    unfold u in no. nia.
Qed.

Lemma raise_one k z x q (near:(bits 20|z-x)) (der:~(bits 20|slope k z z))
    (room:(40<=q)%nat) (nn:0<=x) (deep:(bits q|poly k x)) :
    exists y, 0<=y /\ (bits 20|z-y) /\ (bits (S q)|poly k y).
Proof.
  destruct (Z.eq_dec (poly k x mod bits (S q)) 0) as [hi|lo].
  - exists x;split;[exact nn|split;[exact near|]].
    apply Z.mod_divide;[apply nonzero|exact hi].
  - destruct (advance k z x q 0 near der room nn ltac:(lia)) as [y [gt [same [dv no]]]].
    exists y;split;[lia|split;[assumption|]].
    destruct deep as [a pa]. destruct dv as [b pb].
    assert (an:exists c,a=2*c+1).
    { pose proof (Z.div_mod a 2 ltac:(lia));pose proof (Z.mod_pos_bound a 2 ltac:(lia)).
      destruct (Z.eq_dec (a mod 2) 0);[|exists (a/2);lia].
      exfalso;apply lo. apply Z.mod_divide;[apply nonzero|].
      exists (a/2);rewrite twice,pa;nia. }
    assert (bn:exists c,b=2*c+1).
    { pose proof (Z.div_mod b 2 ltac:(lia));pose proof (Z.mod_pos_bound b 2 ltac:(lia)).
      destruct (Z.eq_dec (b mod 2) 0);[|exists (b/2);lia].
      exfalso;apply no. exists (b/2);rewrite twice,pb;nia. }
    destruct an as [e ->]. destruct bn as [f ->]. exists (e+f+1);rewrite twice;nia.
Qed.

Lemma lift_to k z q u (nn:0<=z) (deep:(bits q|poly k z)) (der:~(bits 20|slope k z z))
    (room:(40<=q<=u)%nat) :
    exists y, 0<=y /\ (bits 20|z-y) /\ (bits u|poly k y).
Proof.
  destruct room as [old le]. induction le as [|u le [x [pos [same yes]]]].
  - exists z;split;[exact nn|split;[rewrite Z.sub_diag;apply Z.divide_0_r|exact deep]].
  - exact (raise_one _ _ _ u same der ltac:(lia) pos yes).
Qed.

Lemma raise_to_miss k w xs (data:Data k w xs)
    (acc:depth (fact k)=w) (old:(40<=2*k+w)%nat) z (inc:In z xs) d
    (big:(2*k<=d)%nat) T :
    exists n:nat,(T<n)%nat /\ low (Z.of_nat n)=low z /\
      at_depth d (Z.of_nat (RowScale.ways n k)) /\ ~hit n k.
Proof.
  destruct (sample data z inc) as [nn [value [der _]]].
  assert (start:(bits (2*k+w)|poly k z)).
  { eapply Z.divide_trans;[|exact value].
    rewrite concat,Z.mul_comm; apply Z.mul_divide_mono_r;exact (scale data). }
  destruct (lift_to k z (2*k+w) (S (d+w)) nn start der ltac:(lia)) as [x [xp [same high]]].
  pose proof (positive d) as live.
  destruct (advance k z x (d+w) (Z.of_nat T+bits d) same der ltac:(lia) xp ltac:(lia))
    as [y [long [near [change under]]]].
  assert (right:at_depth (d+w) (poly k y)).
  { split.
    - replace (poly k y) with (poly k y-poly k x+poly k x) by ring.
      apply Z.divide_add_r;[exact change|apply (lower _ _ _ (Nat.le_succ_diag_r _));exact high].
    - intro paid. apply under. apply Z.divide_sub_r;assumption. }
  set (n:=Z.to_nat y). assert (en:Z.of_nat n=y) by (unfold n;lia).
  exists n. split;[lia|split].
  - rewrite en. apply (lower 8 20 _ ltac:(lia)) in near. change (256|z-y) in near.
    destruct near as [u hu]. unfold low;replace z with (y+u*256) by lia;rewrite Z.mod_add by lia;reflexivity.
  - rewrite <-en,poly_eq in right. destruct right as [ok no].
    assert (depths:at_depth d (Z.of_nat (RowScale.ways n k))).
    { split.
      - apply (strip (fact k) _ d (d+w));[pose proof (positive_fact data);lia|lia|exact ok].
      - intro more;apply no. rewrite Z.mul_comm. exact (combine _ _ _ _ more (scale data)). }
    split;[exact depths|].
    assert (one:FlatRoster.bin n 1=n).
    { destruct n as [|n];[reflexivity|].
      pose proof (FlatRoster.count n 0%nat). rewrite FlatRoster.left in H;lia. }
    pose proof (RowScale.larger n 1 k (ZeroLabels.live data)).
    cbn [RowScale.ways] in H. rewrite one in H.
    intros [_ [b e]]. unfold OddArithmetic.power in e.
    apply (proj2 depths). rewrite e,Nat2Z.inj_pow.
    assert (d<b)%nat.
    { apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia))).
      assert (Z.of_nat (2^d)<Z.of_nat n) by (rewrite Nat2Z.inj_pow;unfold bits in long;lia).
      lia. }
    apply (raise_bits (S d) b);lia.
Qed.

Definition late k a :=
  forall d,(2*k<=d)%nat -> forall T,exists n:nat,(T<n)%nat /\ low (Z.of_nat n)=a /\
      at_depth d (Z.of_nat (RowScale.ways n k)) /\ ~hit n k.
Theorem after k w xs (data:Data k w xs) (acc:depth (fact k)=w) (old:(40<=2*k+w)%nat) a :
    late k a <-> ending k a.
Proof.
  split.
  - intro h. destruct (h (2*k)%nat (Nat.le_refl _) O) as [n [_ [eq [[yes _] _]]]].
    exists n;split;assumption.
  - intro h. apply (labels _ _ _ data) in h. apply in_map_iff in h.
    destruct h as [z [<- inc]].
    intros d big T. exact (raise_to_miss _ _ _ data acc old _ inc d big T).
Qed.

Definition representatives16 : list Z :=
  [20400046096;33;34993570882;32599907459;12492093700;55969479173;2881672198;12214003719;
   10361884680;35613040649;32441548810;20196458507;68627922956;17605459981;33640153102;22279618575].
Lemma data16 : Data 16 15 representatives16.
Proof. apply checked;vm_compute;reflexivity. Qed.

Theorem sixteen a : late 16 a <-> ending 16 a.
Proof. apply (after _ _ _ data16);[vm_compute;reflexivity|lia]. Qed.
Theorem eighteen a : late 18 a <-> ending 18 a.
Proof. apply (after _ _ _ data18);[vm_compute;reflexivity|lia]. Qed.
Theorem twenty a : late 20 a <-> ending 20 a.
Proof. apply (after _ _ _ data20);[vm_compute;reflexivity|lia]. Qed.

Definition available k d T a :=
  exists n:nat,(T<n)%nat /\ low (Z.of_nat n)=a /\
    at_depth d (Z.of_nat (RowScale.ways n k)) /\ ~hit n k.
Definition distinguishes k d T m :=
  forall a b, available k d T a -> available k d T b -> Z.land m a=Z.land m b -> a=b.

Lemma exact_test k d T m (same:forall a, late k a <-> ending k a)
    (hi:(2*k<=d)%nat) : distinguishes k d T m <-> separates k m.
Proof.
  assert (e:forall a,available k d T a <-> ending k a).
  { intro a;split.
    - intros [n [_ [eq [[dv _] _]]]]. exists n;split;[|exact eq].
      exact (lower _ _ _ hi dv).
    - intro h. exact ((proj2 (same a)) h d hi T). }
  split; intros h a b ha hb;apply h;apply e;assumption.
Qed.

Theorem five d m T (hi:(36<=d)%nat) (sm:0<=m<256) :
    distinguishes 18 d T m <-> keeps m 143.
Proof. rewrite (exact_test _ _ _ _ eighteen hi); apply mask18;exact sm. Qed.
Theorem six d m T (hi:(40<=d)%nat) (sm:0<=m<256) :
    distinguishes 20 d T m <-> keeps m 175.
Proof. rewrite (exact_test _ _ _ _ twenty hi); apply mask20;exact sm. Qed.
