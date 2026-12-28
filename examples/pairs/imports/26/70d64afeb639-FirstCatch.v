From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.

Module B := FlatRoster.
Module D := DeeperRows.
Definition reading n g i := Nat.gcd g (B.bin n i).
Definition step n p := S (n-p).
Definition target n p := D.prime p /\ p<=n /\ step n p < p.
Definition eligible n p g := target n p /\ Nat.divide p g.
Definition clear n p g := reading n g (n-p)=1.
Definition fresh a b := b / Nat.gcd a b.
Definition jump n g i := fresh (reading n g i) (reading n g (S i)).

Lemma across n i : S i * B.bin n (S i) = (n-i) * B.bin n i.
Proof.
  destruct (le_dec i n) as [u|u].
  - pose proof (B.count n i) as K. rewrite B.next in K;nia.
  - rewrite !B.out by lia;lia.
Qed.

Lemma positive n i : i<=n -> 0<B.bin n i.
Proof.
  induction i as [|i IH];intro H;[rewrite B.left;lia|].
  specialize (IH ltac:(lia)). pose proof (across n i). nia.
Qed.
Lemma cannot p n i (pr:D.prime p) (small:n<p) (b:i<=n) :
    ~ Nat.divide p (B.bin n i).
Proof.
  induction i as [|i IH];[rewrite B.left;apply B.noUnit;easy|].
  intro h. pose proof (Nat.divide_mul_r _ (S i) _ h) as H.
  rewrite across in H. destruct (D.splitPrime _ _ _ pr H) as [a|a].
  - pose proof (Nat.divide_pos_le p (n-i) ltac:(lia) a);lia.
  - apply IH;[lia|easy].
Qed.

(* Room B's one-digit reduction, used at both ends of the row. *)
Theorem band p n i (pr:D.prime p) (lo:p<=n) (hi:n<p+p) (cap:i<=n) :
    Nat.divide p (B.bin n i) <-> n-p<i /\ i<p.
Proof.
  assert (pos:1<p) by exact (proj1 pr).
  assert (M:n mod p=n-p).
  { replace n with (n-p+1*p) at 1 by lia. rewrite Nat.Div0.mod_add,Nat.mod_small;lia. }
  assert (K:n/p=1).
  { replace n with (n-p+1*p) by lia. rewrite Nat.div_add,Nat.div_small;lia. }
  destruct (lt_dec i p) as [a|a].
  - pose proof (B.digit p n 0 i pr a) as E.
    rewrite Nat.mul_0_l,Nat.add_0_l,M,B.left in E. rewrite E.
    destruct (lt_dec (n-p) i) as [h|h].
    + rewrite B.out by lia. split;[lia|intros;right;apply Nat.divide_0_r].
    + pose proof (cannot p (n-p) i pr ltac:(lia) ltac:(lia)).
      pose proof (B.noUnit p pr). intuition lia.
  - pose proof (B.digit p n 1 (i-p) pr ltac:(lia)) as E.
    replace (1*p+(i-p)) with i in E by lia.
    rewrite M,K,B.edge in E. rewrite E.
    pose proof (cannot p (n-p) (i-p) pr ltac:(lia) ltac:(lia)).
    pose proof (B.noUnit p pr). intuition lia.
Qed.

Lemma seen p n g i (h:eligible n p g) (hi:i<=n) :
    Nat.divide p (reading n g i) <-> step n p<=i /\ i<p.
Proof.
  destruct h as [[pr [lo L]] d]. unfold step in *.
  unfold reading;rewrite B.gcd_test,band by (auto;lia). intuition lia.
Qed.
Theorem earliest n p g (h:eligible n p g) :
    0<step n p /\ step n p<n /\ Nat.divide p (reading n g (step n p)) /\
    forall i, 0<i -> i<n -> Nat.divide p (reading n g i) -> step n p<=i.
Proof.
  pose proof h as [[pr [lo hi]] _]. unfold step in hi.
  assert (cap:step n p<n) by (unfold step;lia).
  split;[unfold step;lia|split;[exact cap|split]].
  - apply (seen p n g (step n p) h (Nat.lt_le_incl _ _ cap));unfold step;lia.
  - intros i _ u z;apply (seen p n g i h (Nat.lt_le_incl _ _ u)) in z;tauto.
Qed.

Lemma rebuild a b : fresh a b * Nat.gcd a b=b.
Proof.
  rewrite Nat.mul_comm;unfold fresh. symmetry.
  apply Nat.Div0.div_exact. apply Nat.Lcm0.mod_divide. apply Nat.gcd_divide_r.
Qed.
Lemma part a b t : 0<b -> Nat.divide b (a*t) -> Nat.divide (fresh a b) t.
Proof.
  intros pos D0. assert (z:Nat.gcd a b<>0) by (intro e;apply Nat.gcd_eq_0 in e;lia).
  apply (proj1 (Nat.mul_divide_cancel_r _ _ _ z)). rewrite rebuild,Nat.mul_comm.
  rewrite <-Nat.gcd_mul_mono_r. apply Nat.gcd_greatest;[exact D0|apply Nat.divide_factor_l].
Qed.
Lemma upper n g i (h:i<n) : Nat.divide (jump n g i) (n-i).
Proof.
  unfold jump,reading. apply part.
  - pose proof (positive n (S i) h).
    destruct (Nat.eq_dec (Nat.gcd g (B.bin n (S i))) 0);[apply Nat.gcd_eq_0 in e;lia|lia].
  - rewrite <-Nat.gcd_mul_mono_r. apply Nat.gcd_greatest.
    + apply Nat.divide_mul_l,Nat.gcd_divide_l.
    + rewrite Nat.mul_comm,<-across. apply Nat.divide_mul_r,Nat.gcd_divide_r.
Qed.
Theorem recover n p g (h:eligible n p g) : jump n g (n-p)=p.
Proof.
  pose proof h as [[pr [lo hi]] _].
  destruct (earliest n p g h) as [_ [a [b _]]].
  unfold step in *.
  pose proof (upper n g (n-p) ltac:(lia)) as top.
  replace (n-(n-p)) with p in top by lia.
  apply Nat.divide_antisym;[exact top|].
  rewrite <-(rebuild (reading n g (n-p)) (reading n g (S (n-p)))) in b.
  destruct (D.splitPrime _ _ _ pr b) as [x|x];[exact x|].
  pose proof (Nat.divide_trans _ _ _ x (Nat.gcd_divide_l _ _)) as y.
  apply (seen p n g (n-p) h ltac:(lia)) in y. unfold step in y. lia.
Qed.
