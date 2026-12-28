From Stdlib Require Import ZArith Zcong Arith Lia List.
Require Import PolynomialRows SplitRows.
Open Scope Z_scope.

Lemma odd_parts n : 0<n -> exists d p, 0<p /\ Z.Odd p /\ n=bits d*p.
Proof.
  intro N. destruct (extract n ltac:(lia)) as [u U].
  exists (depth n),(2*u+1).
  split;[pose proof (positive (depth n));nia|]. split;[exists u;ring|exact U].
Qed.
Lemma odd_times a b : Z.Odd a -> Z.Odd b -> Z.Odd (a*b).
Proof. intros [u ->] [v ->]. exists (2*u*v+u+v). ring. Qed.
Lemma odd_exp p d : Z.Odd p -> Z.Odd (p^Z.of_nat d).
Proof.
  intro H;induction d;[exists 0;reflexivity|].
  rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. now apply odd_times.
Qed.
Lemma cop p d : Z.Odd p -> Z.coprime (bits d) p.
Proof.
  intros [u U]. apply Z.coprime_pow_l;[lia|]. unfold Z.coprime.
  rewrite <-Z.gcd_mod by lia.
  replace p with (1+u*2) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lift_power x y d : (x|y) -> (x^Z.of_nat d|y^Z.of_nat d).
Proof.
  intros [i ->]. rewrite Z.pow_mul_l. apply Z.divide_factor_r.
Qed.
Lemma nested_power p i j : (i<=j)%nat -> (p^Z.of_nat i|p^Z.of_nat j).
Proof.
  intro H. replace j with (i+(j-i))%nat by lia.
  rewrite Nat2Z.inj_add,Z.pow_add_r by lia. apply Z.divide_factor_l.
Qed.

Lemma mod_diff p x y : p<>0 -> x mod p = y mod p -> (p|x-y).
Proof.
  intros P H. rewrite !Z.mod_eq in H by exact P.
  exists (x/p-y/p). rewrite Z.mul_sub_distr_r; lia.
Qed.
Definition correct p v e := ((-e*Z.invmod v p-1) mod p)+1.
Lemma correct_ok p v e : 0<p -> Z.coprime v p ->
  0<correct p v e<=p /\ (p|e+v*correct p v e).
Proof.
  intros P V. unfold correct. set (i:=Z.invmod v p).
  split;[pose proof (Z.mod_pos_bound (-e*i-1) p P);lia|].
  destruct (mod_diff p _ _ ltac:(lia) (Z.invmod_coprime' _ _ V)) as [r R]. fold i in R.
  rewrite Z.mod_eq by lia. exists (-e*r-v*((-e*i-1)/p)).
  replace ((-e*r-v*((-e*i-1)/p))*p) with (-e*(r*p)-v*((-e*i-1)/p)*p) by ring.
  rewrite <-R;ring.
Qed.

(* Repetition of two ordinary powers gives a positive return to 1. *)
Lemma clash (f:nat->nat) xs : NoDup xs ->
  NoDup (map f xs) \/ exists i j,In i xs /\ In j xs /\ (i<j)%nat /\ f i=f j.
Proof.
  induction xs as [|a xs IH];intro U;[left;constructor|].
  inversion U;subst. destruct (IH ltac:(assumption)) as [N|[i [j [I [J [L F]]]]]].
  - destruct (in_dec Nat.eq_dec (f a) (map f xs)) as [H|H].
    + apply in_map_iff in H. destruct H as [u [E I]]. right.
      assert (u<>a) by (intro;subst;contradiction).
      destruct (lt_dec a u);[exists a,u|exists u,a];cbn;intuition lia.
    + left;constructor;auto.
  - right;exists i,j;cbn;auto.
Qed.
Lemma turn p : 0<p -> Z.Odd p -> exists t,(0<t)%nat /\ (p|bits t-1).
Proof.
  intros P O. set (f:=fun i=>Z.to_nat (bits i mod p)).
  destruct (clash f _ (seq_NoDup (S (Z.to_nat p)) 0)) as [N|[i [j [_ [_ [L F]]]]]].
  - assert (I:incl (map f (seq 0 (S (Z.to_nat p)))) (seq 0 (Z.to_nat p))).
    { intros a A. apply in_map_iff in A. destruct A as [u [<- _]].
      rewrite in_seq. unfold f;pose proof (Z.mod_pos_bound (bits u) p P);lia. }
    pose proof (NoDup_incl_length N I).
    rewrite length_map,!length_seq in H. lia.
  - exists (j-i)%nat. split;[lia|].
    apply (Z.gauss p (bits i)).
    + replace (bits i*(bits (j-i)-1)) with (bits j-bits i) by
       (rewrite Z.mul_sub_distr_l,<-concat;replace (i+(j-i))%nat with j by lia;ring).
      apply mod_diff;[lia|]. unfold f in F.
      pose proof (Z.mod_pos_bound (bits i) p P). pose proof (Z.mod_pos_bound (bits j) p P). lia.
    + rewrite Z.gcd_comm. now apply cop.
Qed.
