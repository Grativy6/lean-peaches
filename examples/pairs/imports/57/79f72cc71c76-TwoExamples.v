(* Two actual multipliers distinguish the tests at every allowed width. *)
From Stdlib Require Import Arith PeanoNat Lia Bool.
Require Import ScreenDigits.
Require BandCount.
Open Scope nat_scope.
Definition lit x s r := exists j,s<j<=s+r /\ x j=true.
Definition pass m x := lit x 6 7 /\ forall j,j<BandCount.levels m ->
    lit x (BandCount.stage (S j)-1) (j+10).
Definition bright m t := BandCount.portion m (BandCount.levels m) t=true.
Lemma light m t s r : s+r<=m -> (BandCount.lit m s r t=true <-> lit (digits m t) s r).
Proof.
  intro U. unfold BandCount.lit,lit,digits. rewrite Nat.leb_le.
  set (a:=t mod 2^(m-s)).
  assert (P:2^(m-s-r)<>0) by (apply Nat.pow_nonzero;lia).
  assert (R:a<2^(m-s)) by (apply Nat.mod_upper_bound,Nat.pow_nonzero;lia).
  split.
  - intro V. assert (A:0<a) by lia.
    assert (T:m-s-r<=Nat.log2 a) by (apply Nat.log2_le_pow2;lia).
    assert (J:Nat.log2 a<m-s) by (apply Nat.log2_lt_pow2;lia).
    exists (m-Nat.log2 a). split;[lia|].
    replace (m-(m-Nat.log2 a)) with (Nat.log2 a) by lia.
    pose proof (Nat.bit_log2 a ltac:(lia)) as E.
    exact (eq_trans (eq_sym (Nat.mod_pow2_bits_low t (m-s) _ J)) E).
  - intros [j [J A]]. assert (H:Nat.testbit a (m-j)=true).
    { unfold a. rewrite Nat.mod_pow2_bits_low by lia. exact A. }
    destruct (Nat.eq_dec a 0) as [Z|Z];[rewrite Z,Nat.bits_0 in H;discriminate|].
    destruct (le_dec (2^(m-s-r)) a) as [D|D];[easy|].
    assert (I:Nat.log2 a < m-s-r) by (apply Nat.log2_lt_pow2;lia).
    rewrite Nat.bits_above_log2 in H by lia;discriminate.
Qed.

Lemma passes m t x : 28<=m -> (forall j,1<=j<=m -> digits m t j=x j) ->
   (bright m t <-> pass m x).
Proof.
  intros L D.
  assert (J:forall s r,s+r<=m->(BandCount.lit m s r t=true <-> lit x s r)).
  { intros s r E. rewrite light by lia. unfold lit.
    split.
    - intros [j [K V]]. exists j. split;[lia|]. now rewrite <-D by lia.
    - intros [j [K V]]. exists j. split;[lia|]. now rewrite D by lia. }
  assert (V:forall n,n<=BandCount.levels m ->
    (BandCount.portion m n t=true <-> lit x 6 7 /\
       forall j,j<n -> lit x (BandCount.stage (S j)-1) (j+10))).
  { induction n;intro T;cbn [BandCount.portion].
    - rewrite J by lia. split;[intro;split;[easy|intros;lia]|tauto].
    - rewrite andb_true_iff,IHn by lia.
      rewrite J by (apply (proj2 (BandCount.room m n L T))).
      split.
      + intros [[A B] C]. split;[easy|]. intros j U.
        destruct (Nat.eq_dec j n);[now subst|apply B;lia].
      + intros [A B]. split;[split;[easy|intros;apply B;lia]|apply B;lia]. }
  apply V;lia.
Qed.

Definition first i := orb (i=?2) (orb (i=?7) (10<?i)).
Definition second m i := orb (i=?5) (andb (13<?i) (i<?m)).
Lemma first_ok m : 28<=m -> usable m first /\ gate m first /\ pass m first.
Proof.
  intro L. split;[split;[easy|exists 2;split;[lia|easy]]|].
  split.
  - left. split.
    + unfold first. rewrite (proj2 (Nat.ltb_lt 10 m) ltac:(lia)). now rewrite !orb_true_r.
    + unfold strip. change (128<=264<133 \/ 256<=264<266 \/ 384<=264<398). lia.
  - split.
    + exists 7. split;[lia|easy].
    + intros j J. pose proof (BandCount.spaced j).
      pose proof (BandCount.lower j). exists (BandCount.stage (S j)).
      split;[lia|]. unfold first. rewrite (proj2 (Nat.ltb_lt 10 (BandCount.stage (S j))) ltac:(lia)). now rewrite !orb_true_r.
Qed.

Lemma low_ok m i : second m i=true <-> i=5 \/ 13<i<m.
Proof. unfold second. now rewrite orb_true_iff,andb_true_iff,Nat.eqb_eq,!Nat.ltb_lt. Qed.
Lemma second_ok m : 28<=m -> usable m (second m) /\ ~gate m (second m) /\ ~pass m (second m).
Proof.
  intro L. split;[split;[easy|exists 5;split;[lia|easy]]|].
  split.
  - intros [[E _]|[s [S B]]].
    + apply low_ok in E. lia.
    + pose proof (room _ _ L S). destruct (Nat.eq_dec s 4) as [->|U].
      * specialize (B 5 ltac:(change (4<5<=13);lia)). discriminate.
      * assert (J:13<head s) by (unfold head;rewrite (proj2 (Nat.eqb_neq _ _) U);lia).
        assert (A:second m (head s)=true) by (apply low_ok;lia).
        specialize (B _ (conj (proj1 H) (Nat.le_refl _))). congruence.
  - intros [[j [J V]] _]. apply low_ok in V. lia.
Qed.

Definition allowed m t := 1<=t<=2^(m-1).
Lemma lift m x : 28<=m -> usable m x ->
   exists t,allowed m t /\ (gate m (digits m t)<->gate m x) /\ (bright m t<->pass m x).
Proof.
  intros L U. destruct (realize _ _ L U) as [t [A D]].
  exists t. split;[exact A|]. split;[apply respect|now apply passes];[easy|].
  pose proof (tall m L). intros j J. apply D. unfold asked in J;lia.
Qed.

Theorem both m : 28<=m ->
   (exists t,allowed m t /\ gate m (digits m t) /\ bright m t) /\
   (exists t,allowed m t /\ ~gate m (digits m t) /\ ~bright m t).
Proof.
  intro L. destruct (first_ok m L) as [A [B C]],(second_ok m L) as [D [E F]].
  destruct (lift _ _ L A) as [u [U [G H]]],(lift _ _ L D) as [v [V [I J]]].
  split;[exists u|exists v];tauto.
Qed.
