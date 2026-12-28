(* Witnesses for every relevant modulus. Start with a difference
   invisible to the other prime factors, but matching the small example
   at the one prime that still needs the last reading. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require Import Columns PrimeLoad TurnLength LastFactor.

Lemma prime_in_period m k p (K:0<k) (P:D.prime p) :
    Nat.divide p (period m k) -> Nat.divide p m.
Proof.
  unfold period. rewrite (proj2 (Nat.eqb_neq k 0)) by lia. intro I.
  destruct (D.splitPrime _ _ _ P I) as [E|E];[assumption|].
  assert (V:forall q,In q (factors m k)->D.prime q) by (intros q J;apply marked in J;tauto).
  exact (proj1 (proj2 (proj1 (marked m k p) (known k _ _ K V P E)))).
Qed.

Lemma disjoint p w k (K:0<k) (P:D.prime p) (W:0<w) (N:~Nat.divide p w) :
   Nat.gcd (period w k) (period p k)=1.
Proof.
  apply apart;[apply period_pos;assumption|].
  intros q Q S T. apply (prime_in_period _ k _ K Q) in S,T.
  destruct (proj2 P _ T) as [E|E];[pose proof (proj1 Q);lia|subst;contradiction].
Qed.

Lemma combine p w (P:D.prime p) (N:~Nat.divide p w) z :
   (Z.of_nat p|z)%Z -> (Z.of_nat w|z)%Z -> (Z.of_nat (w*p)|z)%Z.
Proof.
  assert (G:Nat.gcd p w=1).
  { destruct (proj2 P _ (Nat.gcd_divide_l p w)) as [G|G];[assumption|].
    exfalso. apply N. rewrite <-G at 1. apply Nat.gcd_divide_r. }
  destruct (Nat.gcd_bezout_pos p w ltac:(pose proof (proj1 P);lia)) as (a&b&F).
  rewrite G in F. apply (f_equal Z.of_nat) in F. rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul in F.
  change (Z.of_nat 1) with 1%Z in F.
  intros [x X] [y Y]. exists (y*Z.of_nat a-x*Z.of_nat b)%Z. rewrite Nat2Z.inj_mul.
  replace ((y*Z.of_nat a-x*Z.of_nat b)* (Z.of_nat w*Z.of_nat p))%Z with
    ((y*Z.of_nat w)*(Z.of_nat a*Z.of_nat p)-(x*Z.of_nat p)*(Z.of_nat b*Z.of_nat w))%Z by ring.
  rewrite <-Y,<-X,F. ring.
Qed.

Lemma extend p w k u n (P:D.prime p) (W:0<w) (N:~Nat.divide p w)
    (K:0<k) (small:window p k u n (k-1)) (bad:~Nat.divide p u) : sharp (w*p) k.
Proof.
  destruct (Nat.gcd_bezout_pos _ (period p k) (period_pos w k W)) as (a&b&E).
  rewrite (disjoint p w k K P W N) in E.
  set (d:=u+b*u*period p k).
  assert (M:Nat.divide (period w k) d).
  { exists (a*u). unfold d. replace (a*u*period w k) with (a*period w k*u) by ring. rewrite E;ring. }
  assert (B:Nat.divide p (period p k)).
  { unfold period. rewrite (proj2 (Nat.eqb_neq k 0)) by lia. apply Nat.divide_factor_l. }
  assert (notp:~Nat.divide p d).
  { intro T. apply bad. unfold d in T. rewrite Nat.add_comm in T.
    assert (F:Nat.divide p (b*u*period p k)) by now apply Nat.divide_mul_r.
    exact (Nat.divide_add_cancel_r _ _ _ F T). }
  assert (H:window (w*p) k d n (k-1)).
  { intros i I. apply combine;[exact P|exact N| |exact (proj2 (tail_test w k d 0) M (n+i) ltac:(lia))].
    change (agrees p k d (n+i)). unfold agrees,diff. apply modulo. unfold d.
    rewrite Nat.add_assoc. rewrite (shifted p k (b*u*period p k) (Nat.divide_factor_r _ _) (n+i+u)).
    exact (proj1 (modulo p _ _) (small i I)). }
  exists n,d. split;[exact H|]. intro T. apply notp.
  eapply Nat.divide_trans;[apply Nat.divide_factor_r|exact (proj1 (last_test _ _ _ _ K H) T)].
Qed.

Lemma saturated n k (L:n<=k) : Sums n k=2^n.
Proof.
  induction L;[apply RowScale.all|].
  unfold Sums in *. cbn [RowScale.ways]. rewrite F.out,Nat.add_0_r by lia. assumption.
Qed.
Lemma two k : window 2 k 1 1 (k-1).
Proof.
  intros i I. unfold agrees,diff. apply modulo.
  rewrite !saturated by lia. replace (1+i+1) with (1+(i+1)) by lia.
  assert (E:forall j,2^(1+j) mod 2=0).
  { intro j. rewrite Nat.pow_add_r,Nat.mul_comm. change ((2^j*2) mod 2=0). apply Nat.Div0.mod_mul. }
  now rewrite !E.
Qed.
Lemma three k : window 3 k 2 0 (k-1).
Proof.
  intros i I. unfold agrees,diff. apply modulo.
  rewrite !saturated by lia. rewrite Nat.pow_add_r.
  replace (2^(0+i)*2^2) with (2^(0+i)+2^(0+i)*3) by (change (2^2) with 4;ring).
  apply Nat.Div0.mod_add.
Qed.

Lemma cofactor m p (U:once p m) : exists w, m=w*p /\ 0<w /\ ~Nat.divide p w.
Proof.
  destruct U as [[w E] K]. exists w. split;[exact E|]. split.
  - destruct w;[exfalso;apply K;exists 0;lia|lia].
  - intros [x X]. apply K. exists x. rewrite E,X;ring.
Qed.
Theorem special_tie m k (K:0<k) (M:special m) : sharp m k.
Proof.
  destruct M as [L|L];destruct (cofactor _ _ L) as [w [E [W N]]];subst m.
  - apply (extend 2 w k 1 1 D.prime2 W N K (two k)).
    intro d. apply Nat.divide_1_r in d. lia.
  - apply (extend 3 w k 2 0 D.prime3 W N K (three k)).
    intros [a A]. lia.
Qed.

Theorem iff_last m k (P:0<m) (K:4<=k) : sharp m k <-> special m.
Proof.
  split;[intros (n&d&W&T);exact (exact_factor m k d n P K W T)|apply special_tie;lia].
Qed.

Lemma move m k z (M:Nat.divide (period m k) z) d n :
  agrees m k d n <-> agrees m k d (n+z).
Proof.
  unfold agrees,diff. rewrite !modulo.
  replace (n+z+d) with (n+d+z) by lia. rewrite !(shifted _ _ z M). reflexivity.
Qed.

Theorem late m k a b (P:0<m) (H:sharp m k) :
  exists n d,a<=n /\ b<=d /\ window m k d n (k-1) /\ ~tail m k d n.
Proof.
  destruct H as (x&y&W&T). set (q:=period m k). pose proof (period_pos m k P) as Q;fold q in Q.
  exists (x+a*q),(y+b*q). split;[nia|split;[nia|split]].
  - intros i I. specialize (W i I). replace (x+a*q+i) with (x+i+a*q) by lia.
    apply (proj1 (move m k (a*q) (Nat.divide_factor_r _ _) _ _)).
    unfold agrees,diff. rewrite modulo,Nat.add_assoc,(shifted m k (b*q) (Nat.divide_factor_r _ _)).
    exact (proj1 (modulo _ _ _) W).
  - intro A. apply T. apply tail_test. apply tail_test in A.
    rewrite Nat.add_comm in A.
    exact (Nat.divide_add_cancel_r _ _ _ (Nat.divide_factor_r _ _) A).
Qed.

Theorem uniform k w :
   (forall m n d,window m k d n w -> tail m k d n) <-> k<=w.
Proof.
  split.
  - intro A. destruct (le_dec k w) as [J|J];[assumption|exfalso].
    assert (T:special 2).
    { left. split;[apply Nat.divide_refl|]. intros [s S];lia. }
    destruct (special_tie 2 k ltac:(lia) T) as (n&d&W&H).
    apply H,A. intros i I;apply W;lia.
  - intros L m n d H x _. apply (full m k d n);intros i I;apply H;lia.
Qed.
Theorem small m k (P:0<m) (K:k=1 \/ k=2) : sharp m k <-> 1<m.
Proof.
  split.
  - intros (n&d&_&H). destruct (lt_dec 1 m);[assumption|exfalso].
    replace m with 1 in H by lia. apply H. intros x _. unfold agrees. apply modulo.
    now rewrite !Nat.mod_1_r.
  - intro G. assert (W:window m k 1 (m-1) (k-1)).
    { intros i I. replace i with 0 by lia. replace k with 2 by lia.
      unfold agrees,diff. rewrite Nat.add_0_r. replace (m-1+1) with (S (m-1)) by lia.
      change (Z.of_nat m|Z.of_nat (Sums (S (m-1)) (S 1))-Z.of_nat (Sums (m-1) (S 1)))%Z.
      unfold Sums. rewrite RowScale.legal, Nat2Z.inj_add. fold Sums.
      rewrite slope1. exists 1%Z. lia. }
    exists (m-1),1. split;[exact W|]. intro H.
    pose proof (proj1 (last_test m k 1 (m-1) ltac:(lia) W) H). apply Nat.divide_1_r in H0;lia.
Qed.
Theorem exception : sharp 4 3.
Proof.
  assert (W:window 4 3 5 1 (3-1)).
  { intros i I. assert (i=0 \/ i=1) by lia. unfold agrees,diff. apply modulo.
    destruct H as [->| ->];vm_compute;reflexivity. }
  exists 1,5. split;[exact W|]. intro T.
  pose proof (proj1 (last_test 4 3 5 1 ltac:(lia) W) T) as H. destruct H as [x X];lia.
Qed.

Theorem first_miss m k n d (K:0<k) (W:window m k d n (k-1)) :
   agrees m k d (n+(k-1)) <-> Nat.divide m d.
Proof.
  rewrite <- (last_test m k d n K W). split;[|intro T;apply T;lia].
  intros A r _. apply (full m k d n);intros i I.
  destruct (Nat.eq_dec i (k-1)) as [->|N];[assumption|apply W;lia].
Qed.

Theorem worked : window 42 17 1568 0 16 /\ ~agrees 42 17 1568 16.
Proof.
  assert (A:Nat.divide (period 14 17) 1568) by (exists 1;vm_compute;reflexivity).
  assert (B:Nat.divide (period 3 17) 1566) by (exists 58;vm_compute;reflexivity).
  assert (W:window 42 17 1568 0 16).
  { intros i I. apply (combine 3 14 D.prime3).
    - intro d. apply Nat.Lcm0.mod_divide in d. discriminate.
    - change (agrees 3 17 (2+1566) (0+i)).
      pose proof (proj2 (tail_test 3 17 _ 0) B (0+i+2) ltac:(lia)) as E.
      unfold agrees,diff in *. rewrite modulo,Nat.add_assoc, (proj1 (modulo 3 _ _) E).
      exact (proj1 (modulo _ _ _) (three 17 i I)).
    - exact (proj2 (tail_test 14 17 _ 0) A (0+i) ltac:(lia)). }
  split;[exact W|]. intro E.
  pose proof (proj1 (first_miss 42 17 0 1568 ltac:(lia) W) E) as D0.
  apply Nat.Lcm0.mod_divide in D0. discriminate.
Qed.
