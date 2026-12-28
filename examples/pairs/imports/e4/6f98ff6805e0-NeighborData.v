(* Reduce the row and the next row by the same prime. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import ResidueRow AllExponents IntegerShifts OneFactor OddDescent.
Local Open Scope Z_scope.

Lemma lift m x y k (h:(m|x-y)) : (m|x^Z.of_nat k-y^Z.of_nat k).
Proof.
  induction k;[change (m|0);apply Z.divide_0_r|].
  rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
  replace (x*x^Z.of_nat k-y*y^Z.of_nat k) with
    (x*(x^Z.of_nat k-y^Z.of_nat k)+(x-y)*y^Z.of_nat k) by ring.
  apply Z.divide_add_r;[now apply Z.divide_mul_r|now apply Z.divide_mul_l].
Qed.
Lemma rep a p e (pr:D.prime p) : (Z.of_nat p|two (a*p^e)-two a).
Proof.
  assert (step:(Z.of_nat p|two (p^e)-2)).
  { induction e.
    - change (Z.of_nat p|0);apply Z.divide_0_r.
    - rewrite Nat.pow_succ_r' by lia.
      unfold two at 1;rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
      fold (two p). replace (two p^Z.of_nat (p^e)-2) with
        ((two p^Z.of_nat (p^e)-2^Z.of_nat (p^e))+(two (p^e)-2)) by (unfold two;ring).
      apply Z.divide_add_r;[exact (lift _ _ _ _ (fermat p pr))|exact IHe]. }
  rewrite Nat.mul_comm. unfold two. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia.
  exact (lift _ _ _ _ step).
Qed.

Lemma gcd_positive a b (h:0<b) : 0<Z.gcd a b.
Proof.
  pose proof (Z.gcd_nonneg a b).
  destruct (Z.eq_dec (Z.gcd a b) 0);[rewrite Z.gcd_eq_0 in e|];lia.
Qed.
Lemma divides_one a (pos:0<a) (h:(a|1)) : a=1.
Proof. apply Z.divide_1_r in h;lia. Qed.

Lemma unit_product a x y (l:Z.gcd a x=1) (r:Z.gcd a y=1) : Z.gcd a (x*y)=1.
Proof.
  apply Z.gcd_unique;try apply Z.divide_1_l;try lia.
  intros q qa qboth.
  assert (cop:Z.gcd q x=1).
  { apply Z.divide_antisym_nonneg;[apply Z.gcd_nonneg|lia| |apply Z.divide_1_l].
    rewrite <-l;apply Z.gcd_greatest;[eapply Z.divide_trans;[apply Z.gcd_divide_l|exact qa]|apply Z.gcd_divide_r]. }
  rewrite <-r;apply Z.gcd_greatest;[assumption|exact (Z.gauss q x y qboth cop)].
Qed.
Lemma gcd_first a b x (d:(x|a)) (c:Z.gcd a b=1) : Z.gcd x b=1.
Proof.
  apply Z.divide_antisym_nonneg;[apply Z.gcd_nonneg|lia| |apply Z.divide_1_l].
  rewrite <-c;apply Z.gcd_greatest.
  - eapply Z.divide_trans;[apply Z.gcd_divide_l|exact d].
  - apply Z.gcd_divide_r.
Qed.
Lemma clean p H x (hi:(16<p)%nat) (all:good p H) (part:(x|H)) :
   Z.gcd x (16*6435)=1.
Proof.
  assert (small:forall t,0<t<=16 -> Z.gcd x t=1).
  { intros t pos;pose proof (gcd_positive x t ltac:(lia)).
    pose proof (Z.divide_pos_le _ _ (proj1 pos) (Z.gcd_divide_r x t)).
    pose proof (all _ ltac:(exact H0) (Z.divide_trans _ _ _ (Z.gcd_divide_l x t) part)).
    destruct (Z.eq_dec (Z.gcd x t) 1);[assumption|].
    pose proof (Z.divide_pos_le _ (Z.gcd x t-1) ltac:(lia) H2);lia. }
  change (Z.gcd x (16*(9*(5*(11*13))))=1).
  repeat apply unit_product;apply small;lia.
Qed.

Lemma join x y z (cop:Z.gcd x y=1) (a:(x|z)) (b:(y|z)) : (x*y|z).
Proof.
  destruct a as [w ->]. rewrite Z.mul_comm in b.
  rewrite Z.gcd_comm in cop. destruct (Z.gauss _ _ _ b cop) as [t ->].
  exists t;ring.
Qed.
Lemma pair_div a b c d (x:(a|b)) (y:(c|d)) : (a*c|b*d).
Proof. destruct x as [w ->],y as [v ->]. exists (w*v);ring. Qed.
Lemma product_gcd m : Z.gcd m (16*6435) = Z.gcd m 16*Z.gcd m 6435.
Proof.
  set (g:=Z.gcd m (16*6435)).
  pose proof (gcd_positive m (16*6435) ltac:(lia)) as pos;fold g in pos.
  pose proof (gcd_positive m 16 ltac:(lia)).
  pose proof (gcd_positive m 6435 ltac:(lia)).
  assert (cop:Z.gcd (Z.gcd m 16) (Z.gcd m 6435)=1).
  { rewrite Z.gcd_comm. apply (gcd_first 6435 _ _ (Z.gcd_divide_r _ _)).
    rewrite Z.gcd_comm. apply (gcd_first 16 _ _ (Z.gcd_divide_r _ _));reflexivity. }
  apply Z.divide_antisym_nonneg;[lia|nia| |].
  - pose proof (remove_gcd g 6435 16 pos (Z.gcd_divide_r _ _)) as u.
    assert (d:(Z.gcd g 16|Z.gcd m 16)) by (apply Z.gcd_greatest;
      [eapply Z.divide_trans;[apply Z.gcd_divide_l|apply Z.gcd_divide_l]|apply Z.gcd_divide_r]).
    assert (eq:g=Z.gcd g 16*(g/Z.gcd g 16)).
    { pose proof (gcd_positive g 16 ltac:(lia)).
      apply Z.div_exact;[lia|apply Z.mod_divide;[lia|apply Z.gcd_divide_l]]. }
    assert (v:(g/Z.gcd g 16|Z.gcd m 6435)).
    { apply Z.gcd_greatest;[|assumption].
      eapply Z.divide_trans;[|exact (Z.gcd_divide_l m (16*6435))].
      fold g. exists (Z.gcd g 16);exact eq. }
    rewrite eq. exact (pair_div _ _ _ _ d v).
  - apply Z.gcd_greatest.
    + apply join;[exact cop|apply Z.gcd_divide_l|apply Z.gcd_divide_l].
    + apply pair_div;apply Z.gcd_divide_r.
Qed.

Definition fixed s r := Z.gcd s 16 * Z.gcd r 6435.
Definition reserve a := two a-1.
Definition cap a := 720720 * reserve a.
Definition upperCap a := 1680 * reserve a.
Definition stamp s r c := Z.gcd c (16*6435)=fixed s r.
Definition pair a p s r c d :=
   0<c /\ 0<d /\ (c|cap a) /\ (d|upperCap a) /\ Z.gcd c d=1 /\
   stamp s r c /\ stamp (s+1) (r+1) d /\
   (Z.of_nat p|c+1-d) /\ (Z.of_nat p|sample (d-1)-two a).

Lemma push m c x (t:m=c*x) (unit:Z.gcd x (16*6435)=1) :
    Z.gcd m (16*6435)=Z.gcd c (16*6435).
Proof.
  apply Z.divide_antisym_nonneg;try apply Z.gcd_nonneg.
  - apply Z.gcd_greatest;[|apply Z.gcd_divide_r].
    apply (Z.gauss _ x);[rewrite (Z.mul_comm x c),<-t;apply Z.gcd_divide_l|].
    apply (gcd_first (16*6435) _ _ (Z.gcd_divide_r _ _)).
    now rewrite Z.gcd_comm.
  - apply Z.gcd_greatest;[rewrite t;apply Z.divide_mul_l,Z.gcd_divide_l|apply Z.gcd_divide_r].
Qed.
Lemma take_out p H m B (hi:(16<p)%nat) (ok:good p H)
   (pos:0<m) (posB:0<B) (div:(m|B*H)) :
    exists c,0<c /\ (c|m) /\ (c|B) /\ (Z.of_nat p|m-c) /\
      Z.gcd c (16*6435)=Z.gcd m (16*6435).
Proof.
  set (c:=Z.gcd m B).
  pose proof (gcd_positive m B posB) as cp;fold c in cp.
  assert (cm:(c|m)) by apply Z.gcd_divide_l.
  assert (eq:m=c*(m/c)) by (apply Z.div_exact;[lia|apply Z.mod_divide;[lia|exact cm]]).
  pose proof (remove_gcd m H B pos div) as hd;fold c in hd.
  pose proof (ok (m/c) ltac:(nia) hd) as small.
  exists c;split;[assumption|split;[assumption|split;[apply Z.gcd_divide_r|split]]].
  - replace (m-c) with (c*(m/c-1)) by nia;now apply Z.divide_mul_r.
  - symmetry;exact (push _ _ _ eq (clean _ _ _ hi ok hd)).
Qed.
Lemma reduce_count p n t (pr:D.prime p) (hi:(16<p)%nat)
    (non:0<=t) (near:(Z.of_nat p|Z.of_nat n-t)) :
    (Z.of_nat p|sample t-amount n 16).
Proof.
  set (j:=Z.to_nat t). assert (e:Z.of_nat j=t) by (unfold j;lia).
  assert (same:(n mod p=j mod p)%nat).
  { apply Nat2Z.inj;rewrite !Nat2Z.inj_mod,e. destruct near as [v ne].
    replace (Z.of_nat n) with (t+v*Z.of_nat p) by lia;apply Z_mod_plus_full. }
  rewrite <-e,sample_eq. unfold amount.
  apply Z.mod_divide;[lia|]. rewrite Zminus_mod,<-!Nat2Z.inj_mod.
  rewrite (row_digit p n 16 pr hi),(row_digit p j 16 pr hi),same,Z.sub_diag.
  apply Z.mod_0_l;lia.
Qed.

Theorem get_pair n a p e (pr:D.prime p) (hi:(16<p)%nat) (pa:(0<a)%nat)
    (safe:reserve a<Z.of_nat p) (nz:(0<n)%nat)
    (eq:(R.ways n 16=2^(a*p^e))%nat) :
    exists c d,pair a p (Z.of_nat n mod 16) (Z.of_nat n mod 6435) c d.
Proof.
  destruct (geom a (p^e)) as [H [value rem]].
  pose proof (all_factors p a e H pr pa safe value rem) as all.
  assert (ra:0<two a-1).
  { unfold two. pose proof (Z.pow_le_mono_r 2 1 (Z.of_nat a) ltac:(lia) ltac:(lia)).
    change (2<=2^Z.of_nat a) in H0;lia. }
  pose proof (count_power _ _ eq) as hit;fold (two (a*p^e)) in hit.
  pose proof (base_case n 16 ltac:(lia)) as lc.
  pose proof (upper n 8 ltac:(lia)) as uc.
  change (Z.of_nat (S n)|1680*(amount n 16-1)) in uc.
  rewrite hit,value,Z.mul_assoc in lc,uc.
  destruct (take_out p H (Z.of_nat n) (cap a) hi all ltac:(lia)
    ltac:(unfold cap,reserve;lia) lc) as [c [pc [cn [capc [left cl]]]]].
  destruct (take_out p H (Z.of_nat (S n)) (upperCap a) hi all ltac:(lia)
    ltac:(unfold upperCap,reserve;lia) uc) as [d [pd [dn [capd [right dl]]]]].
  rewrite Nat2Z.inj_succ in right,dl,dn.
  exists c,d. unfold pair. split;[exact pc|split;[exact pd|split;[exact capc|split;[exact capd|]]]].
  assert (right1:(Z.of_nat p|Z.of_nat n-(d-1))) by
    (replace (Z.of_nat n-(d-1)) with (Z.succ (Z.of_nat n)-d) by ring;exact right).
  split.
  - apply Z.gcd_unique;try lia;try apply Z.divide_1_l.
    intros v a1 a2. replace 1 with (Z.succ (Z.of_nat n)-Z.of_nat n) by lia.
    apply Z.divide_sub_r;[exact (Z.divide_trans _ _ _ a2 dn)|exact (Z.divide_trans _ _ _ a1 cn)].
  - split;[unfold stamp,fixed;rewrite cl,product_gcd,!Z.gcd_mod by lia;
      rewrite (Z.gcd_comm 16),(Z.gcd_comm 6435);reflexivity|].
    split.
    + unfold stamp,fixed. rewrite dl,product_gcd.
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n+1) by lia.
      assert (roll:forall x t,t<>0 -> Z.gcd (x mod t+1) t=Z.gcd (x+1) t).
      { intros x t z. rewrite (Z.gcd_comm _ t),<- (Z.gcd_mod (x mod t+1) t z),
          Z.add_mod_idemp_l,Z.gcd_mod,Z.gcd_comm by lia;reflexivity. }
      now rewrite !roll by lia.
    + split.
      * replace (c+1-d) with ((Z.succ (Z.of_nat n)-d)-(Z.of_nat n-c)) by ring.
        now apply Z.divide_sub_r.
      * pose proof (reduce_count p n (d-1) pr hi ltac:(lia) right1) as same.
        rewrite hit in same.
        replace (sample (d-1)-two a) with
          ((sample (d-1)-two (a*p^e))+ (two (a*p^e)-two a)) by ring.
        apply Z.divide_add_r;[exact same|now apply rep].
Qed.
