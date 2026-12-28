(* Room A. The distance to the next inaccurate starting position is
   attained on every late tail. *)
From Stdlib Require Import ZArith PeanoNat Arith Lia.
Require Import PublicCounter ShiftedRow TwinLag OddSpacing.
Require RowScale FlatRoster.

Lemma odd_within n j : exists i, i<=j /\ (row (n+i) (S j) mod 2=1)%Z.
Proof.
  induction j as [|j [i [I H]]].
  - exists 0. rewrite row1. split;[lia|reflexivity].
  - pose proof (Z.mod_pos_bound (row (n+i) (S (S j))) 2 ltac:(lia)) as R.
    destruct (Z.eq_dec (row (n+i) (S (S j)) mod 2) 1) as [A|A].
    + exists i. split;[lia|assumption].
    + exists (S i). split;[lia|]. rewrite Nat.add_succ_r,(proj2 init),Z.add_mod by lia.
      replace (row (n+i) (S (S j)) mod 2)%Z with 0%Z by lia. rewrite H; reflexivity.
Qed.

Lemma enough n j (L:n<=j) : row n (S j)=unit n.
Proof.
  rewrite read_row. unfold unit,pow. induction L.
  - now rewrite RowScale.all.
  - cbn [RowScale.ways]. rewrite FlatRoster.out,Nat.add_0_r by lia. assumption.
Qed.

Lemma repeat m j (L:j<block m) n r :
  (row (n+block m*r) (S j) mod 2=row n (S j) mod 2)%Z.
Proof.
  induction r.
  - now rewrite Nat.mul_0_r,Nat.add_0_r.
  - rewrite Nat.mul_succ_r,Nat.add_assoc.
    destruct (row_parity (S m) (n+block m*r) (S j)) as [q E].
    change (pow (S m)) with (block m) in E.
    replace (S j-block m) with 0 in E by lia. rewrite row0 in E.
    replace (row (n+block m*r+block m) (S j))
      with (row (n+block m*r) (S j)+(-q)*2)%Z by lia.
    now rewrite Z_mod_plus_full.
Qed.

Lemma quiet m k start (lo:block m<=k) (hi:k<2*block m) :
   exists n,start<=n /\ forall j,j<k-block m -> (marker m k (n+j) mod 2=0)%Z.
Proof.
  pose proof (power (S m)) as B. change (0<block m) in B.
  exists (pow m+1+block m*start). split;[nia|].
  intros j H. unfold marker. replace (S k-block m) with (S (k-block m)) by lia.
  replace (pow m+1+block m*start+j+pow m)
     with (S j+block m*S start) by (rewrite Nat.mul_succ_r,split_block;lia).
  rewrite (repeat m (k-block m) ltac:(lia)),enough,unit_step by lia.
  apply Z.mod_divide;[lia|apply Z.divide_factor_l].
Qed.

Definition sees m a k t u start w :=
   forall n,start<=n -> exists j,j<=w /\ ~fits k (n+j) (space m a u) t (2*a+3).
Theorem exact_window m a k t u start w (lo:block m<=k) (hi:k<2*block m) :
   sees m a k t u start w <-> 2<=t mod 4 /\ k-block m<=w.
Proof.
  split.
  - intro Q. destruct (quiet m k start lo hi) as (n&N&H).
    destruct (Q n N) as (j&J&D). rewrite same_iff in D by lia.
    split;[lia|]. destruct (le_dec (k-block m) w);[assumption|].
    exfalso. apply D. right. apply H;lia.
  - intros [T W] n _. destruct (odd_within (n+pow m) (k-block m)) as (j&J&H).
    exists j. split;[lia|]. rewrite (same_iff _ _ _ _ _ _ hi).
    unfold marker. replace (S k-block m) with (S (k-block m)) by lia.
    replace (n+j+pow m) with (n+pow m+j) by lia. lia.
Qed.

Theorem exact_odd m a k b start u (lo:block m<=k) (hi:k<2*block m) :
   (forall n,start<=n -> forall t, fits k n (space m a u) t b) <-> b<=2*a+2.
Proof.
  split;[|intros;apply guaranteed;lia].
  intro H. destruct (le_dec b (2*a+2));[assumption|].
  destruct (proj2 (exact_window m a k 2 u start (k-block m) lo hi)
    (conj (Nat.le_refl _) (Nat.le_refl _)) start (Nat.le_refl _)) as [j [_ D]].
  exfalso. apply D. unfold fits.
  eapply Z.divide_trans;[apply (shrink _ b);lia|]. apply H;lia.
Qed.
