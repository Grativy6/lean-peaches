(* Move the bounded samples to every finer choice of integer representatives.
   Only the original residue width is used for the printed tags. *)
From Stdlib Require Import Arith ZArith List Lia.
Require Import LiftBits WordRows Reconstruction Readings53 Generators53 Decode53 TagChecks LocalSamples.
Open Scope Z_scope.

Lemma sub p x y z w (s:same p x y) (t:same p z w) : same p (x-z) (y-w).
Proof. destruct s as [a h]. destruct t as [b g]. exists (a-b);nia. Qed.
Lemma odd_scale p c x y (pos:0<=p) (odd:c mod 2=1) (h:same p (c*x) (c*y)) : same p x y.
Proof. rewrite !(Z.mul_comm c) in h. exact (cancel _ _ _ _ pos odd h). Qed.
Lemma shift_three z (ok:z mod 3=0) : 3*(z/3)=z.
Proof. pose proof (Z.div_mod z 3 ltac:(lia));lia. Qed.
Lemma delta_eq u : 3*delta u=u^3-u.
Proof.
  apply shift_three. replace (u^3) with (u*u*u) by ring.
  rewrite Zminus_mod,Z.mul_mod,(Z.mul_mod u u) by lia.
  pose proof (Z.mod_pos_bound u 3 ltac:(lia)).
  destruct (Z.eq_dec (u mod 3) 0);[now rewrite e|].
  destruct (Z.eq_dec (u mod 3) 1);[now rewrite e|].
  replace (u mod 3) with 2 by lia;reflexivity.
Qed.
Lemma delta_copy p u w (pos:0<=p) (t:same p u w) : same p (delta u) (delta w).
Proof.
  apply (odd_scale p 3 _ _ pos eq_refl). rewrite !delta_eq.
  apply sub;[apply power;auto;lia|exact t].
Qed.
Lemma val_copy p a z s (h:same p z s) : same p (val a z) (val a s).
Proof.
  induction a as [|a m ih];[apply refl|].
  change (same p (a+z*val m z) (a+s*val m s)).
  apply plus;[apply refl|now apply mul].
Qed.
Lemma smaller k i m (hk:(k<m)%nat) : (skip i k<S m)%nat.
Proof. unfold skip;destruct (Nat.ltb_spec k i);lia. Qed.

Lemma slope_copy a z s (h:same 28 z s) : same 28 (slope4 a z) (slope4 a s).
Proof.
  unfold slope4.
  repeat first [apply refl | apply sub | apply plus | apply mul | apply power;[exact h|lia] | exact h].
Qed.

Lemma factor_copy n m a z s (h:same 28 z s) (eq:same 28 n m)
    (first:(n-a) mod 3=0) (last:(m-a) mod 3=0) :
    same 28 (factor4 n a z) (factor4 m a s).
Proof.
  unfold factor4. apply plus;[apply refl|]. apply mul;[|now apply slope_copy].
  apply (odd_scale 28 3 _ _ ltac:(lia) eq_refl).
  rewrite (shift_three _ first),(shift_three _ last). apply sub;[assumption|apply refl].
Qed.

Lemma lift4_copy n i t (h:same 28 n (point seed4 i)) (t0:n mod 3=Z.of_nat t) :
   same 28 n (lift4 i t) /\ (n-Z.of_nat t) mod 3=0 /\ (lift4 i t-Z.of_nat t) mod 3=0.
Proof.
  unfold lift4. split.
  - eapply chain;[exact h|]. exists (-((Z.of_nat t-point seed4 i) mod 3));ring.
  - pose proof (Z.div_mod n 3 ltac:(lia)).
    pose proof (Z.div_mod (Z.of_nat t-point seed4 i) 3 ltac:(lia)).
    change (2^28) with 268435456. split.
    + apply Z.mod_divide;[lia|exists (n/3);lia].
    + apply Z.mod_divide;[lia|].
      exists (89478485*((Z.of_nat t-point seed4 i) mod 3)-
        (Z.of_nat t-point seed4 i)/3);lia.
Qed.

Theorem transfer4 n i t k z (hi:(i<4)%nat) (ht:(t<3)%nat) (hk:(k<3)%nat)
    (h:same 28 n (point seed4 i)) (t0:n mod 3=Z.of_nat t)
    (small:same 28 z (point seed4 (skip i k))) :
    seen 6 11 (column4 n t z) (vals (read4 i t) k) (exps (read4 i t) k).
Proof.
  intros j hj.
  pose proof (use_each 6 _ (use_each 3 _ (use_each 3 _ (use_each 4 _ samples4 i hi) t ht) k hk) j hj) as ok.
  eapply (accept 28 11 _ (read4 i t k j) _ ltac:(lia));[|exact ok].
  unfold column4. destruct (Nat.eqb j 4).
  - destruct (lift4_copy _ _ _ h t0) as [a [b c]].
    exact (factor_copy _ _ _ _ _ small a b c).
  - destruct j as [|[|[|[|j]]]];cbn [fixed4];try apply refl;
      apply factor_copy;try exact small;try apply refl;reflexivity.
Qed.

Lemma at6 u i t (h:same 72 (Z.of_nat t+15*u) (point seed6 i)) :
   same 72 u (lift6 i t).
Proof.
  unfold lift6. destruct h as [v e]. exists (4407542050678335532783*v-14*u).
  change (2^72) with 4722366482869645213696 in *. lia.
Qed.

Lemma final_copy t u w z s (a:same 72 u w) (b:same 72 z s) :
    same 72 (final6 t u z) (final6 t w s).
Proof.
  unfold final6.
  repeat first [apply refl|apply val_copy;exact b|apply plus|apply mul|
    apply power;[exact a|lia]|apply delta_copy;[lia|exact a]|exact a].
Qed.

Theorem transfer6 u i t k z (hi:(i<6)%nat) (ht:(t<15)%nat) (hk:(k<5)%nat)
    (h:same 72 (Z.of_nat t+15*u) (point seed6 i))
    (small:same 72 z (point seed6 (skip i k))) :
    seen 9 11 (column6 t u z) (vals (read6 i t) k) (exps (read6 i t) k).
Proof.
  intros j hj. unfold vals,exps,read6,column6. destruct (Nat.eqb_spec j 8) as [->|ne].
  - pose proof (use_each 5 _ (use_each 15 _ (use_each 6 _ moving6 i hi) t ht) k hk) as ok.
    exact (accept 72 11 _ _ _ ltac:(lia) (final_copy t _ _ _ _ (at6 _ _ _ h) small) ok).
  - pose proof (use_each 6 _ (use_each 8 _ constant6 j ltac:(lia)) _ (smaller k i 5 hk)) as ok.
    eapply (accept 72 11 _ _ _ ltac:(lia));[apply val_copy,small|exact ok].
Qed.

Lemma at8 n i k z d (h:same 104 n (point seed8 i))
    (small:same 104 z (point seed8 (skip i k))) (divide:same 104 (315*d) (n-z)) :
    same 104 d (adjust8 i k).
Proof.
  set (q:=19252191972989998275429295665139).
  pose proof (chain _ _ _ _ divide (sub _ _ _ _ _ h small)) as norm.
  assert (inverse:same 104 1 (315*q)) by (exists (-299);reflexivity).
  unfold adjust8. replace d with (d*1) at 1 by ring.
  eapply chain;[apply (mul _ d d _ _ (refl _ _) inverse)|].
  replace (d*(315*q)) with (315*d*q) by ring. apply mul;[exact norm|apply refl].
Qed.

Lemma patch8 j l z (hj:(j<21)%nat) (hl:(l<8)%nat) (small:same 104 z (point seed8 l)) :
    line 20 (val (part8 j) z) (order (fix_at corrRead8 j l)) (stamp (fix_at corrRead8 j l)).
Proof.
  pose proof (use_each 8 _ (use_each 21 _ patches8 j hj) l hl) as ok.
  eapply (accept 104 20 _ _ _ ltac:(lia));[apply val_copy,small|exact ok].
Qed.

Theorem transfer8 n i a b c k z d (hi:(i<8)%nat)
    (ha:(a<9)%nat) (hb:(b<5)%nat) (hc:(c<7)%nat) (hk:(k<7)%nat)
    (h:same 104 n (point seed8 i)) (small:same 104 z (point seed8 (skip i k)))
    (divide:same 104 (315*d) (n-z)) :
    seen 12 20 (column8 a b c d z) (vals (read8 i a b c) k) (exps (read8 i a b c) k).
Proof.
  intros j hj. pose proof (smaller k i 7 hk) as hl.
  unfold vals,exps,read8,column8. destruct (Nat.ltb_spec j 11) as [lt|ge].
  - pose proof (use_each 8 _ (use_each 11 _ constant8 j lt) _ hl) as ok.
    eapply (accept 104 20 _ _ _ ltac:(lia));[apply val_copy,small|exact ok].
  - unfold combine,last8. apply combine_tags;[|apply patch8;try lia;assumption].
    apply combine_tags;[|apply patch8;try lia;assumption].
    apply combine_tags;[|apply patch8;try lia;assumption].
    pose proof (use_each 7 _ (use_each 8 _ moving8 i hi) k hk) as ok.
    exact (accept 104 20 _ _ _ ltac:(lia) (at8 _ _ _ _ _ h small divide) ok).
Qed.
