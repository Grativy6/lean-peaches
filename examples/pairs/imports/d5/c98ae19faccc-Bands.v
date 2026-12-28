From Stdlib Require Import List ZArith Arith Lia.
Require Import OddArithmetic RowScale ShortPrice Survivors.
Require PolynomialRows Separate.
Import ListNotations.
Open Scope nat_scope.

Lemma blocks n k a : 0<a -> k*a<=n -> a^k <= F.bin n k.
Proof.
  intro P. revert n. induction k;intros n H.
  - rewrite F.left,Nat.pow_0_r;lia.
  - rewrite Nat.mul_succ_l in H. destruct n;[lia|].
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ (S k) ltac:(lia))).
    rewrite F.count,Nat.pow_succ_r',Nat.mul_assoc.
    apply Nat.mul_le_mono;[rewrite Nat.mul_succ_l;exact H|apply IHk;lia].
Qed.
Definition width k := S (Nat.log2 (k-1)).
Definition start k := k*width k+fee k.
Definition height k j := start k+(k-1)*(power j-1).
Definition bill k j := k*start k+k*(k-1)*j.
Lemma last n k : F.bin n k<=ways n k.
Proof. destruct k;[rewrite F.left;easy|cbn [ways];lia]. Qed.
Lemma bit_width n : n < power (S (Nat.log2 n)).
Proof. destruct n;[change (0<2);lia|apply Nat.log2_spec;lia]. Qed.

Lemma low n k t h : 2<=k -> start k+(k-1)*h<=t ->
  power t<=n -> hit n k -> Nat.divide (power (ticket k (t+h))) (ways n k).
Proof.
  intros K T L [_ [b E]].
  assert (W:width k<=t) by (unfold start in T;nia).
  assert (P:k*power (t-width k) <=n).
  { apply Nat.le_trans with (power (width k)*power (t-width k)).
    - apply Nat.mul_le_mono_r. unfold width. pose proof (bit_width (k-1));lia.
    - rewrite <-pp. replace (width k+(t-width k)) with t by lia. exact L. }
  pose proof (Nat.le_trans _ _ _ (blocks n k _ (p_pos _) P) (last n k)) as G.
  rewrite E in *. apply big_dvd.
  unfold power in G. rewrite <-Nat.pow_mul_r in G.
  apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))) in G.
  unfold start in T. unfold ticket. nia.
Qed.
Lemma apartBelow w s : (forall n, In n s -> n<power (S w)) -> Separate.apart w s.
Proof.
  intros hi x X y Y ne D. specialize (hi x X) as H. specialize (hi y Y) as G.
  assert (E:PolynomialRows.bits (S w)=Z.of_nat (power (S w))).
  { unfold power. rewrite Nat2Z.inj_pow. reflexivity. }
  rewrite E in D. destruct (lt_dec y x).
  - apply Z.divide_pos_le in D;lia.
  - apply Z.divide_opp_r in D. apply Z.divide_pos_le in D;lia.
Qed.
Theorem band k t h s : 2<=k -> start k+(k-1)*h<=t -> NoDup s ->
  (forall n, In n s -> power t<=n /\ n<power (S (t+h)) /\ hit n k) ->
  length s<=k.
Proof.
  intros K W N H. apply (cap k (t+h) s K N).
  - apply apartBelow. intros n J. apply (H n J).
  - intros n J. destruct (H n J) as [L [_ D]]. exact (low n k t h K W L D).
Qed.


Lemma fewer n k : ways n (S k)<=(n+1)*ways n k.
Proof.
  induction n.
  - cbn [ways]. rewrite F.out by lia. lia.
  - rewrite legal. pose proof (grows n (S n) k ltac:(lia));nia.
Qed.
Lemma upper n k : ways n k<=(n+1)^k.
Proof.
  induction k;[easy|]. rewrite Nat.pow_succ_r'.
  apply Nat.le_trans with ((n+1)*ways n k);[apply fewer|now apply Nat.mul_le_mono_l].
Qed.
Lemma strict k x y : 0<k -> x<y -> ways x k<ways y k.
Proof.
  intros K X. destruct k;[lia|].
  apply Nat.lt_le_trans with (ways (S x) (S k));[|apply grows;lia].
  rewrite legal. pose proof (larger x 0 k ltac:(lia)). cbn [ways] in H. lia.
Qed.
Lemma nodup_map (s:list nat) (f:nat->nat) : NoDup s ->
  (forall x, In x s -> forall y, In y s -> f x=f y -> x=y) -> NoDup (map f s).
Proof.
  intros N. induction N as [|a l B N I];intro E;cbn;constructor.
  - rewrite in_map_iff. intros [y [e Y]]. apply B.
    rewrite (E a (or_introl eq_refl) y (or_intror Y) (eq_sym e)). exact Y.
  - apply I. intros x X y Y. apply E;right;auto.
Qed.

Definition AtMost k t c := forall s:list nat, NoDup s ->
   (forall n, In n s -> n<power t /\ hit n k) -> length s<=c.
Lemma first k t : 2<=k -> AtMost k t (k*t).
Proof.
  intros K s N H. set (f:=fun n => Nat.log2 (ways n k)-1).
  assert (label:forall n, In n s -> f n<k*t /\ ways n k=power (S (f n))).
  { intros n X. destruct (H n X) as [L A].
    destruct A as [G [b E]].
    assert (B:b<=t*k).
    { apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))).
      change (power b<=2^(t*k)). rewrite <-E,Nat.pow_mul_r.
      apply Nat.le_trans with ((n+1)^k);[apply upper|]. apply Nat.pow_le_mono_l.
      rewrite Nat.add_1_r. exact L. }
    assert (U:0<b).
    { pose proof (larger n 1 k ltac:(lia)) as C. cbn [ways] in C. rewrite one_count in C.
      destruct b;[change (ways n k=1) in E;lia|lia]. }
    unfold f. rewrite E. unfold power. rewrite Nat.log2_pow2 by lia.
    split;[nia|]. replace (S (b-1)) with b by lia. reflexivity. }
  assert (D:NoDup (map f s)).
  { apply nodup_map;[auto|]. intros x X y Y e.
    pose proof (proj2 (label x X)) as V. rewrite e,<- (proj2 (label y Y)) in V.
    destruct (Nat.lt_trichotomy x y) as [L|[L|L]];[pose proof (strict k x y ltac:(lia) L)| |pose proof (strict k y x ltac:(lia) L)];lia. }
  assert (I:incl (map f s) (seq 0 (k*t))).
  { intros z Z. apply in_map_iff in Z as [x [<- X]].
    apply in_seq. pose proof (label _ X);lia. }
  pose proof (NoDup_incl_length D I). now rewrite length_map,length_seq in H0.
Qed.
Lemma partition_count (s:list nat) p :
  length (filter p s)+length (filter (fun n=>negb (p n)) s)=length s.
Proof. induction s;[easy|]. cbn. destruct (p a);cbn;lia. Qed.
Lemma extend k t c h : 2<=k -> start k+(k-1)*h<=t ->
  AtMost k t c -> AtMost k (t+S h) (c+k).
Proof.
  intros K W E s N H. set (p:=fun n=>Nat.ltb n (power t)).
  pose proof (E (filter p s) (NoDup_filter _ N)) as T.
  pose proof (band k t h (filter (fun n=>negb (p n)) s) K W (NoDup_filter _ N)) as B.
  rewrite <- (partition_count s p). apply Nat.add_le_mono.
  - apply T. intros x X. apply filter_In in X as [X L]. unfold p in L.
    split;[apply Nat.ltb_lt;auto|apply (H _ X)].
  - apply B. intros x X. apply filter_In in X as [X L]. unfold p in L.
    split;[apply Bool.negb_true_iff,Nat.ltb_ge in L;auto|].
    replace (S (t+h)) with (t+S h) by lia. apply (H _ X).
Qed.


Theorem envelope k j : 2<=k -> AtMost k (height k j) (bill k j).
Proof.
  intro K. induction j.
  - unfold height,bill. change (power 0) with 1.
    rewrite Nat.sub_diag,!Nat.mul_0_r,!Nat.add_0_r. now apply first.
  - pose proof (p_pos j) as P.
    assert (steps:forall i, AtMost k (height k j+i*power j) (bill k j+k*i)).
    { induction i as [|i I].
      - now rewrite Nat.mul_0_l,Nat.mul_0_r,!Nat.add_0_r.
      - pose proof (extend k (height k j+i*power j) (bill k j+k*i) (power j-1) K ltac:(unfold height;lia) I) as A.
        rewrite Nat.mul_succ_l,Nat.mul_succ_r,!Nat.add_assoc.
        replace (S (power j-1)) with (power j) in A by lia. exact A. }
    replace (height k (S j)) with (height k j+(k-1)*power j)
      by (unfold height;rewrite du;nia).
    replace (bill k (S j)) with (bill k j+k*(k-1)) by (unfold bill;nia).
    apply steps.
Qed.
Theorem universal k m s :
  2<=k -> NoDup s -> (forall n, In n s -> n<=m /\ hit n k) ->
  length s <= bill k (S (Nat.log2 (Nat.log2 m))).
Proof.
  intros K N H. apply (envelope _ _ K s N). intros n X.
  destruct (H n X) as [L A]. split;[|auto].
  apply Nat.le_lt_trans with m;[auto|].
  apply Nat.lt_le_trans with (power (S (Nat.log2 m)));[apply bit_width|].
  apply mono. pose proof (bit_width (Nat.log2 m)).
  unfold height,start,width. nia.
Qed.

Definition sparse k := exists a b:nat, forall m (s:list nat), NoDup s ->
    (forall n, In n s -> n<=m /\ hit n k) ->
    length s<=a+b*Nat.log2 (Nat.log2 m).
Lemma old_family k j : k<=1 ->
  exists s, NoDup s /\ length s=power j-1 /\
      forall n, In n s -> n<=power (power j) /\ hit n k.
Proof.
  intro K. set (f:=fun i=>power (i+2)-1).
  assert (U:forall i,4<=power (i+2)) by
    (intro i;change (power 2<=power (i+2));apply mono;lia).
  exists (map f (seq 0 (power j-1))). split.
  - apply nodup_map;[apply seq_NoDup|]. intros x _ y _ E.
    assert (D:power (x+2)=power (y+2)) by
      (unfold f in E;pose proof (U x);pose proof (U y);lia).
    unfold power in D. apply Nat.pow_inj_r in D;lia.
  - split;[now rewrite length_map,length_seq|]. intros n N.
    apply in_map_iff in N as [i [<- I]]. apply in_seq in I.
    unfold f. pose proof (U i). split;[pose proof (mono (i+2) (power j) ltac:(lia));lia|].
    split;[lia|]. destruct k as [|[|k]];[exists 0;easy| |lia].
    exists (i+2). cbn [ways]. rewrite one_count. lia.
Qed.
Lemma eventually_large j : 4<=j -> j^2<=power j.
Proof.
  intro L. induction L as [|j L I];[change (16<=16);easy|]. rewrite du. pose proof (Nat.mul_le_mono_r _ _ j L). cbn [Nat.pow] in *. rewrite !Nat.mul_1_r in *. rewrite Nat.mul_succ_l,Nat.mul_succ_r. lia.
Qed.
Theorem sparse_iff k : sparse k <-> 2<=k.
Proof.
  split.
  - intros [a [b H]]. destruct (le_dec 2 k);[lia|].
    set (j:=2*(a+b+2)). destruct (old_family k j ltac:(lia)) as [s [N [L C]]].
    specialize (H _ s N C). rewrite L in H.
    unfold power in H. rewrite !Nat.log2_pow2 in H by lia.
    pose proof (eventually_large j ltac:(unfold j;lia)) as B.
    assert (a+b*j+1 < j^2) by (cbn [Nat.pow];rewrite Nat.mul_1_r;unfold j;nia). unfold power in B. lia.
  - intro K. exists (bill k 1),(k*(k-1)). intros m s N H.
    pose proof (universal k m s K N H). unfold bill in *. nia.
Qed.
