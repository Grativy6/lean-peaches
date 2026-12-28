From Stdlib Require Import List Arith PeanoNat Lia.
Require FlatRoster DeeperRows VoteOverlap.
Import ListNotations.
Require Import FirstCatch PrimeWalk CentralSize.

(* Reciprocal Pascal identity. In any integer multiple of 1,...,n+1
   the quotient by (n+1)*choose(n,i) is an integer. *)
Lemma whole n i L (hi:i<=n)
    (all:forall j,0<j<=S n -> Nat.divide j L) : Nat.divide (S n * B.bin n i) L.
Proof.
  remember (n-i) as gap eqn:E. revert n i E hi all.
  induction gap as [|gap IH];intros n i E hi all.
  - replace i with n by lia;rewrite B.edge,Nat.mul_1_r. apply all;lia.
  - destruct n as [|n];[lia|].
    destruct (IH n i ltac:(lia) ltac:(lia) ltac:(intros;apply all;lia)) as [t T].
    destruct (IH (S n) (S i) ltac:(lia) ltac:(lia) all) as [u U].
    assert (A:S n * B.bin n i=(S n-i)*B.bin (S n) i).
    { pose proof (B.count n i) as K.
      pose proof (across (S n) i). nia. }
    rewrite A in T.
    assert (P:(S n-i)*(t*(S (S n)*B.bin (S n) i))=L*S (S n)) by (rewrite T;ring).
    assert (Q:(S n-i)*(u*(S (S n)*B.bin (S n) i))=L*S i).
    { rewrite U. replace ((S n-i)*(u*(S (S n)*B.bin (S n) i)))
        with (u*(S (S n))*((S n-i)*B.bin (S n) i)) by ring.
      rewrite <-across;ring. }
    exists (t-u). apply (proj1 (Nat.mul_cancel_l _ _ (S n-i) ltac:(lia))).
    rewrite (Nat.mul_sub_distr_r t u),Nat.mul_sub_distr_l,P,Q. nia.
Qed.

Lemma carries n L (live:0<n) (h:forall j,0<j<=2*n -> Nat.divide j L) :
    Nat.divide (middle n) L.
Proof.
  destruct n as [|n];[lia|].
  pose proof (whole (S (n+n)) n L ltac:(lia) ltac:(intros;apply h;lia)) as K.
  rewrite <-B.count in K. unfold middle. replace (S n+S n) with (S (S (n+n))) by lia.
  eapply Nat.divide_trans;[apply Nat.divide_factor_r|exact K].
Qed.

Lemma peel p b (pr:D.prime p) (pos:0<b) :
    exists k r,b=p^k*r /\ ~Nat.divide p r.
Proof.
  induction b using lt_wf_ind.
  destruct (B.divides p b pr) as [[r E]|no].
  - pose proof (proj1 pr).
    destruct (H r ltac:(nia) ltac:(nia)) as [k [w [eq a]]].
    exists (S k),w;split;[rewrite Nat.pow_succ_r';nia|easy].
  - exists 0,b;split;[cbn;lia|easy].
Qed.

Lemma all_powers x L (pos:0<x)
    (h:forall p k, D.prime p -> Nat.divide (p^k) x -> Nat.divide (p^k) L) :
    Nat.divide x L.
Proof.
  induction x using lt_wf_ind.
  destruct (Nat.eq_dec x 1) as [->|other];[apply Nat.divide_1_l|].
  destruct (D.prime_factor x ltac:(lia)) as [p [pr [b E]]].
  pose proof (proj1 pr). assert (P:0<b<x) by nia.
  assert (B0:Nat.divide b x) by (rewrite E;apply Nat.divide_factor_l).
  destruct (H b ltac:(lia) ltac:(lia) ltac:(intros;apply h;auto;eapply Nat.divide_trans;eauto))
     as [c C].
  destruct (peel p b pr (proj1 P)) as [k [r [R no]]].
  assert (V:Nat.divide (p^S k) x) by (exists r;rewrite E,R,Nat.pow_succ_r';ring).
  specialize (h p _ pr V).
  rewrite Nat.pow_succ_r',C,R in h.
  replace (c*(p^k*r)) with ((c*r)*p^k) in h by ring.
  apply (proj1 (Nat.mul_divide_cancel_r _ _ (p^k) (Nat.pow_nonzero p k ltac:(lia)))) in h.
  destruct (D.splitPrime _ _ _ pr h) as [[w W]|a];[exists w;rewrite C,W,E;ring|easy].
Qed.

Lemma last_power p N (p0:2<=p) (live:0<N) :
    exists m,0<m<=N /\ forall k,p^k<=N -> Nat.divide (p^k) m.
Proof.
  assert (strong:forall n,exists j,j<=n /\ p^j<=N /\ forall i,i<=n -> p^i<=N -> i<=j).
  { intro n;induction n as [|n [j [le [H A]]]].
    - exists 0;cbn;intuition lia.
    - destruct (le_dec (p^S n) N) as [z|z].
      + exists (S n);intuition lia.
      + exists j;split;[lia|split;[easy|]]. intros i cap h;apply A;[|easy].
        destruct (Nat.eq_dec i (S n));[subst;easy|lia]. }
  destruct (strong N) as [j [le [hi hi']]].
  exists (p^j). split.
  - pose proof (Nat.pow_nonzero p j ltac:(lia));lia.
  - intros k kN. apply D.lowerPow;apply hi';[|easy].
    assert (k<p^k) by (clear kN;induction k;[cbn;lia|rewrite Nat.pow_succ_r';nia]);lia.
Qed.

Lemma supply K N (live:0<N) :
    exists M,0<M<=N^(K-1) /\ forall p k,2<=p<=K -> p^k<=N -> Nat.divide (p^k) M.
Proof.
  induction K as [|K IH].
  - exists 1;cbn;intuition lia.
  - destruct K as [|K];[exists 1;cbn;intuition lia|].
    destruct IH as [V [[a b] all]].
    destruct (last_power (S (S K)) N ltac:(lia) live) as [W [[c d] H]].
    exists (W*V);split.
    + replace (S (S K)-1) with (S (S K-1)) by lia. rewrite Nat.pow_succ_r'.
      split;[nia|apply Nat.mul_le_mono;easy].
    + intros p k h t. destruct (Nat.eq_dec p (S (S K))) as [->|ne].
      * apply Nat.divide_mul_l,H;easy.
      * apply Nat.divide_mul_r,all;easy || lia.
Qed.
