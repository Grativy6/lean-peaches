From Stdlib Require Import PeanoNat Arith Lia List ZArith.
Require Import OddArithmetic RowScale.
Open Scope nat_scope.

Lemma above n j : j<=n -> 0<F.bin n j.
Proof.
  revert j. induction n;intros [|j] l; try lia;try rewrite F.left;try lia.
  rewrite F.next. specialize (IHn j ltac:(lia));lia.
Qed.
Lemma grows n m k : n<=m -> ways n k<=ways m k.
Proof.
  intro l. induction l;[lia|]. destruct k; [reflexivity|rewrite legal;lia].
Qed.
Lemma half_count n k : hit n k -> 2*k+1<=n /\ Nat.divide (power (2*k)) (ways n k).
Proof.
  intros [low [b val]]. set (j:=n-k-1).
  pose proof (complement n k j ltac:(unfold j;lia)) as sum.
  assert (positive : 1<=ways n j) by (apply (larger n 0);lia).
  assert (smaller:b<n).
  { destruct (Nat.lt_ge_cases b n);[assumption|]. pose proof (mono n b ltac:(lia));lia. }
  pose proof (mono (S b) n smaller) as gap. rewrite du in gap.
  assert (limit:2*k+1<=n).
  { destruct (Nat.le_gt_cases (2*k+1) n);[assumption|].
    pose proof (larger n (S j) k ltac:(unfold j;lia)) as m.
    change (ways n j+F.bin n (S j)<=ways n k) in m.
    pose proof (above n (S j) ltac:(unfold j;lia)). lia. }
  split; [assumption|].
  pose proof (grows _ _ k limit) as le.
  pose proof (complement (2*k+1) k k ltac:(lia)) as middle.
  replace (2*k+1) with (S (2*k)) in middle by lia. rewrite du in middle.
  replace (2*k+1) with (S (2*k)) in le by lia.
  assert (reach:power (2*k)<=power b) by lia.
  rewrite val. apply big_dvd. apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))). exact reach.
Qed.

Lemma pos_common k : 0<common k.
Proof.
  induction k; [now compute|].
  cbn [common]. destruct (Nat.eq_dec (Nat.lcm (common k) (S k)) 0);[|lia].
  apply Nat.lcm_eq_0 in e. lia.
Qed.

(* A descending identity clears every j times its binomial coefficient.
   The two integral quotients differ by the next one. *)
Lemma climb n j L : 0<j -> j<S n ->
 Nat.divide (j*F.bin n j) L ->
 Nat.divide (S j*F.bin (S n) (S j)) L ->
 Nat.divide (j*F.bin (S n) j) L.
Proof.
  intros pos low [a old] [b next].
  rewrite F.count in next.
  assert (nz:0<F.bin n j) by (apply above;lia).
  assert (e:a*j=b*S n).
  { apply (proj1 (Nat.mul_cancel_r _ _ (F.bin n j) ltac:(lia))). nia. }
  assert (h:(S n-j)*F.bin (S n) j=S n*F.bin n j).
  { destruct j;[lia|]. rewrite (F.next n j).
    pose proof (F.count n j) as step. rewrite F.next in step.
    replace (S n-S j) with (n-j) by lia. rewrite Nat.mul_sub_distr_r. nia. }
  exists (a-b).
  replace L with (b*(S n-j)*F.bin (S n) j) by (rewrite <-Nat.mul_assoc,h;now symmetry).
  rewrite (Nat.mul_assoc (a-b) j).
  replace ((a-b)*j) with (b*(S n-j)) by
    (rewrite Nat.mul_sub_distr_l,Nat.mul_sub_distr_r;nia).
  reflexivity.
Qed.

Lemma clears_bin n j : 0<j<=n -> Nat.divide (j*F.bin n j) (common n).
Proof.
  revert j. induction n; intros j range;[lia|].
  assert (down:forall d j,j+d=S n -> 0<j -> Nat.divide (j*F.bin (S n) j) (common (S n))).
  { induction d;intros q size pos.
    - replace q with (S n) by lia. rewrite F.edge,Nat.mul_1_r. apply all_divide;lia.
    - apply climb;try lia.
      + eapply Nat.divide_trans;[apply IHn;lia|apply Nat.divide_lcm_l].
      + apply IHd;lia. }
  apply (down (S n-j));lia.
Qed.


Fixpoint fac n := match n with 0=>1 | S k=>S k*fac k end.
Lemma positive n : 0<fac n.
Proof. induction n; cbn [fac];nia. Qed.
Lemma factorial a b : F.bin (a+b) a * fac a * fac b = fac (a+b).
Proof.
  induction a.
  - rewrite F.left. cbn [fac]. rewrite Nat.add_0_l;ring.
  - replace (S a+b) with (S (a+b)) by lia.
    change (F.bin (S (a+b)) (S a)*(S a*fac a)*fac b = S (a+b)*fac (a+b)).
    rewrite <-IHa. replace (F.bin (S (a+b)) (S a)*(S a*fac a)*fac b)
      with (S a*F.bin (S (a+b)) (S a)*fac a*fac b) by ring.
    rewrite F.count. ring.
Qed.
Lemma symmetry a b : F.bin (a+b) a=F.bin (a+b) b.
Proof.
  apply (proj1 (Nat.mul_cancel_r _ _ (fac a*fac b) ltac:(pose proof (positive a);pose proof (positive b);nia))).
  rewrite Nat.mul_assoc,factorial. rewrite (Nat.add_comm a b), (Nat.mul_comm (fac a) (fac b)).
  rewrite Nat.mul_assoc,factorial. reflexivity.
Qed.
Lemma subsets a b c :
  F.bin (a+b+c) (a+b) * F.bin (a+b) b = F.bin (a+b+c) a * F.bin (b+c) b.
Proof.
  apply (proj1 (Nat.mul_cancel_r _ _ (fac a*fac b*fac c)
     ltac:(assert (0<fac a*fac b*fac c) by (repeat apply Nat.mul_pos_pos;apply positive);lia))).
  rewrite <- (symmetry a b).
  replace (F.bin (a+b+c) (a+b)*F.bin (a+b) a*(fac a*fac b*fac c))
    with (F.bin (a+b+c) (a+b)*(F.bin (a+b) a*fac a*fac b)*fac c) by ring.
  replace (F.bin (a+b+c) a*F.bin (b+c) b*(fac a*fac b*fac c))
    with (F.bin (a+b+c) a*fac a*(F.bin (b+c) b*fac b*fac c)) by ring.
  rewrite !factorial, <- Nat.add_assoc, factorial. reflexivity.
Qed.

Definition central n := F.bin (n+n) n.
Lemma upper_divides n : Nat.divide (common (n+n)) (central n*common n).
Proof.
  apply least. intros d bound.
  destruct (Nat.le_gt_cases d n) as [small|big].
  - apply Nat.divide_mul_r. apply all_divide. lia.
  - set (j:=(d-n)%nat).
    assert (jl:0<j<=n) by (unfold j;lia).
    destruct (clears_bin n j jl) as [v eq].
    assert (link:central n * F.bin n j = F.bin (n+n) (n-j)* F.bin d j).
    { pose proof (subsets (n-j) j n) as h.
      replace (n-j+j) with n in h by lia. replace (j+n) with d in h by (unfold j;lia).
      exact h. }
    assert (adj:Nat.divide d (j*F.bin d j)).
    { destruct j;[lia|]. destruct d;[lia|]. rewrite F.count. apply Nat.divide_factor_l. }
    rewrite eq. replace (central n*(v*(j*F.bin n j))) with (v*j*(central n * F.bin n j)) by ring.
    rewrite link. replace (v*j*(F.bin (n+n) (n-j)*F.bin d j))
      with ((v*F.bin (n+n) (n-j))*(j*F.bin d j)) by ring. now apply Nat.divide_mul_r.
Qed.

Lemma increase n : S n * central (S n) = 2*S (n+n)*central n.
Proof.
  unfold central. replace (S n + S n) with (S (n+S n)) by lia.
  rewrite (F.next (n+S n) n), (symmetry n (S n)).
  replace (n+S n) with (S (n+n)) by lia.
  rewrite Nat.mul_add_distr_l,F.count. ring.
Qed.
Lemma save n : 5<=n -> 4*central n<=power (n+n).
Proof.
  intro h. induction h as [|m hi ih].
  - apply Nat.leb_le;vm_compute;reflexivity.
  - replace (S m+S m) with (2+(m+m)) by lia. rewrite pp.
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ (S m) ltac:(lia))).
    replace (S m*(4*central (S m))) with (4*(S m*central (S m))) by ring.
    rewrite increase. replace (power 2) with 4 by reflexivity. nia.
Qed.

Definition width t := power (S t).
Lemma base16 : power (2*3+2)*common (width 3) < power (2*(width 3-1)).
Proof.
  assert (start: common 16<=720*1000+720).
  { apply Nat.divide_pos_le;[lia|]. apply least. intros i h.
    destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]];[lia| | | | | | | | | | | | | | | | |lia].
    + exists (720*1000+720). zify. lia.
    + exists (360*1000+360). zify. lia.
    + exists (240*1000+240). zify. lia.
    + exists (180*1000+180). zify. lia.
    + exists (144*1000+144). zify. lia.
    + exists (120*1000+120). zify. lia.
    + exists (102*1000+960). zify. lia.
    + exists (90*1000+90). zify. lia.
    + exists (80*1000+80). zify. lia.
    + exists (72*1000+72). zify. lia.
    + exists (65*1000+520). zify. lia.
    + exists (60*1000+60). zify. lia.
    + exists (55*1000+440). zify. lia.
    + exists (51*1000+480). zify. lia.
    + exists (48*1000+48). zify. lia.
    + exists (45*1000+45). zify. lia. }
  replace (width 3) with 16 by reflexivity. replace (power (2*3+2)) with 256 by reflexivity.
  replace (2*(16-1)) with (8+22) by lia. rewrite pp.
  assert (enough : power 22 > 720*1000+720).
  { apply Nat2Z.inj_lt. unfold power. rewrite Nat2Z.inj_pow, Nat2Z.inj_add,Nat2Z.inj_mul.
    apply Z.ltb_lt. vm_compute;reflexivity. }
  change (256*common 16<256*power 22). lia.
Qed.

Lemma width_ge t : S t<=width t.
Proof.
  unfold width. induction t; [cbv;lia|]. rewrite du. lia.
Qed.
Lemma upper_lcm t : 3<=t ->
 power (2*t+2)*common (width t)<power (2*(width t-1)).
Proof.
  intro big. induction big as [|t big ih]; [exact base16|].
  assert (w:16<=width t) by (apply (mono 4);lia).
  set (n:=width t) in *.
  pose proof (Nat.divide_pos_le _ _ (Nat.mul_pos_pos _
    _ (above (n+n) n ltac:(lia)) (pos_common n)) (upper_divides n)) as bound.
  assert (d:4*common (n+n)<=power (n+n)*common n).
  { apply Nat.le_trans with (4*(central n*common n)).
    - now apply Nat.mul_le_mono_l.
    - rewrite Nat.mul_assoc. apply Nat.mul_le_mono_r. apply save;lia. }
  replace (width (S t)) with (n+n) by (unfold n,width;rewrite (du (S t));lia).
  replace (2*S t+2) with ((2*t+2)+2) by lia.
  replace (2*(n+n-1)) with (2*(n-1)+(n+n)) by lia.
  rewrite (pp (2*t+2) 2),(pp (2*(n-1)) (n+n)). change
    (power (2*t+2)*4*common (n+n)<power (2*(n-1))*power (n+n)).
  rewrite <-Nat.mul_assoc. apply Nat.le_lt_trans with
      (power (2*t+2)*(power (n+n)*common n)).
  - now apply Nat.mul_le_mono_l.
  - rewrite (Nat.mul_comm (power (n+n))),Nat.mul_assoc.
    apply Nat.mul_lt_mono_pos_r;auto using p_pos.
Qed.

Definition candidate t x := 0<x /\ Nat.divide (width t*x) (4*common (width t-1)).
Lemma below x t : 3<=t -> candidate t x -> power (3*t+1)*x < power (2*(width t-1)).
Proof.
  intros big [pos div].
  pose proof (Nat.divide_pos_le _ _ (Nat.mul_pos_pos 4 _ ltac:(lia) (pos_common (width t-1))) div) as bound.
  assert (le:common (width t-1)<=common (width t)).
  { apply Nat.divide_pos_le; [apply pos_common|apply least].
    intros;apply all_divide;lia. }
  apply Nat.le_lt_trans with (power (2*t+2)*common (width t));[|now apply upper_lcm].
  replace (3*t+1) with (2*t+S t) by lia. rewrite pp,(pp (2*t) 2).
  replace (power 2) with 4 by reflexivity. unfold width in *. rewrite <- !Nat.mul_assoc.
  apply Nat.mul_le_mono_l. lia.
Qed.
