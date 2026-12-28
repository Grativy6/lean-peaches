(* Explicit finite product. A prime above k would contribute 1. *)
From Stdlib Require Import PeanoNat Arith Lia List Bool.
Require Import Columns PrimeLoad.
Import ListNotations.

Definition primeb p := ((1<?p) &&
   forallb (fun i=>negb (p mod i =? 0)) (seq 2 (p-2)))%bool.
Definition factors m k :=
   filter (fun p=>primeb p && (m mod p =? 0)) (seq 1 k).
Fixpoint high p k :=
  match k with
  | 0=>1
  | S n=>let x:=high p n in if p*x<=?S n then p*x else x
  end.
Fixpoint charge k xs :=
  match xs with
  | []=>1
  | p::ps => high p k * charge k ps
  end.
Definition extra m k := charge k (factors m k).
Definition period m k := if k=?0 then 1 else m*extra m k.

Lemma prime_ok p : primeb p=true <-> D.prime p.
Proof.
  unfold primeb,D.prime. rewrite Bool.andb_true_iff,Nat.ltb_lt,forallb_forall.
  split.
  - intros [P F]. split;[assumption|]. intros i I.
    pose proof (nonzero _ _ ltac:(exact (Nat.lt_trans _ 1 _ (Nat.lt_0_succ _) P)) I).
    pose proof (Nat.divide_pos_le i p ltac:(lia) I).
    destruct (Nat.eq_dec i p);[auto|]. destruct (Nat.eq_dec i 1);[auto|].
    specialize (F i ltac:(apply in_seq;lia)). rewrite Bool.negb_true_iff,Nat.eqb_neq in F.
    now apply Nat.Lcm0.mod_divide in I.
  - intros [P H]. split;[assumption|]. intros i I. apply in_seq in I.
    rewrite Bool.negb_true_iff,Nat.eqb_neq,Nat.Lcm0.mod_divide. intro Dv. specialize (H i Dv). lia.
Qed.
Lemma marked m k p : In p (factors m k) <->
  D.prime p /\ Nat.divide p m /\ p<=k.
Proof.
  unfold factors. rewrite filter_In,in_seq,Bool.andb_true_iff,prime_ok,Nat.eqb_eq,Nat.Lcm0.mod_divide.
  unfold D.prime. intuition lia.
Qed.

Lemma high_shape p k (P:1<p) (K:0<k) :
  (exists j,high p k=p^j) /\ high p k<=k<p*high p k.
Proof.
  destruct k as [|k];[lia|]. clear K. induction k as [|k [[j J] T]].
  - cbn [high]. destruct (Nat.leb_spec (p*1) 1);[lia|].
    split;[exists 0;reflexivity|lia].
  - set (y:=high p (S k)) in *.
    assert (E:high p (S (S k))=(if p*y<=?S (S k) then p*y else y)) by reflexivity.
    rewrite E. destruct (Nat.leb_spec (p*y) (S (S k))).
    + split;[exists (S j);rewrite Nat.pow_succ_r',J;reflexivity|nia].
    + split;[now exists j|lia].
Qed.
Lemma high_div p k e (P:1<p) (K:0<k) (H:p^e<=k) : Nat.divide (p^e) (high p k).
Proof.
  destruct (high_shape p k P K) as [[i E] [_ I]]. rewrite E in I|-*.
  apply D.lowerPow. destruct (le_dec e i);[assumption|].
  assert (p^(S i)<=p^e) by (apply Nat.pow_le_mono_r;lia).
  rewrite Nat.pow_succ_r' in H0. lia.
Qed.
Lemma high_pos p k (P:D.prime p) (K:0<k) : 0<high p k.
Proof.
  destruct (high_shape p k (proj1 P) K) as [[i E] _]. rewrite E.
  pose proof (Nat.pow_nonzero p i ltac:(pose proof (proj1 P);lia));lia.
Qed.

Lemma factor_charge k xs p : In p xs -> Nat.divide (high p k) (charge k xs).
Proof.
  induction xs as [|q xs I];[easy|].
  intros [->|G];cbn [charge];[apply Nat.divide_factor_l|apply Nat.divide_mul_r;now apply I].
Qed.
Lemma charges_pos k xs (K:0<k) (V:forall p,In p xs -> D.prime p) : 0<charge k xs.
Proof.
  induction xs as [|p xs I];[now compute|]. cbn [charge]. apply Nat.mul_pos_pos.
  - apply high_pos;[apply V;now left|assumption].
  - apply I. intros;apply V;now right.
Qed.
Lemma known k xs p (K:0<k) (V:forall q,In q xs -> D.prime q)
    (P:D.prime p) (D0:Nat.divide p (charge k xs)) : In p xs.
Proof.
  induction xs as [|q xs I].
  - apply Nat.divide_1_r in D0. pose proof (proj1 P);lia.
  - cbn [charge] in D0. destruct (D.splitPrime _ _ _ P D0) as [A|A].
    + specialize (V _ (or_introl eq_refl)).
      destruct (high_shape q k (proj1 V) K) as [[i E] _]. rewrite E in A.
      destruct (proj2 V _ (D.primePower _ _ _ P A));[pose proof (proj1 P);lia|auto;now left].
    + right;apply I;[intros;apply V;now right|exact A].
Qed.
Lemma assemble k x xs (K:0<k) (D0:NoDup xs)
    (V:forall p, In p xs -> D.prime p /\ Nat.divide (high p k) x) :
    Nat.divide (charge k xs) x.
Proof.
  induction D0 as [|p xs N D0 ih];[apply Nat.divide_1_l|].
  destruct (V p (or_introl eq_refl)) as [P H].
  apply RowScale.together;[apply apart|exact H|apply ih;intros;apply V;now right].
  - now apply high_pos.
  - intros q Q J T.
    destruct (high_shape p k (proj1 P) K) as [[i E] _]. rewrite E in J.
    destruct (proj2 P _ (D.primePower _ _ _ Q J)) as [L|L];[pose proof (proj1 Q);lia|].
    subst q. apply N. eapply known;try eassumption.
    intros r I. exact (proj1 (V r (or_intror I))).
Qed.

Theorem prime_bill m k x (K:0<k) : Nat.divide (extra m k) x <-> toll m k x.
Proof.
  split.
  - intros H p j P D0 I. destruct j as [|j];[apply Nat.divide_1_l|].
    pose proof (proj1 P).
    assert (p<=p^(S j)).
    { replace p with (p^1) at 1 by now rewrite Nat.pow_1_r. apply Nat.pow_le_mono_r;lia. }
    eapply Nat.divide_trans;[|exact H].
    eapply Nat.divide_trans;[apply (high_div p k (S j) ltac:(lia) K I)|].
    apply factor_charge. apply (proj2 (marked m k p));split;[exact P|split;[exact D0|lia]].
  - intro T. apply assemble;[exact K|apply NoDup_filter,seq_NoDup|].
    intros p H. apply marked in H as [P [D0 _]]. split;[exact P|].
    destruct (high_shape p k (proj1 P) K) as [[i I] U]. rewrite I in *.
    exact (T p i P D0 (proj1 U)).
Qed.
Lemma extra_pos m k (K:0<k) : 0<extra m k.
Proof.
  apply charges_pos;[assumption|intros p I;apply marked in I;tauto].
Qed.
Theorem period_pos m k (M:0<m) : 0<period m k.
Proof.
  unfold period. destruct (Nat.eqb_spec k 0) as [E|E];[lia|].
  apply Nat.mul_pos_pos;[exact M|apply extra_pos;lia].
Qed.

Theorem all_moduli m k d : gone m k d <-> Nat.divide (period m k) d.
Proof.
  unfold period. destruct (Nat.eqb_spec k 0) as [->|K].
  - split;[intros;apply Nat.divide_1_l|intros _ j J;lia].
  - destruct (Nat.eq_dec d 0) as [->|A].
    + split;[intros;apply Nat.divide_0_r|intros _ j J;rewrite F.out by lia;apply Nat.divide_0_r].
    + split.
      * intro G. pose proof (G 1 ltac:(lia)) as Y. rewrite RowScale.one_count in Y.
        destruct Y as [x X]. assert (M:0<m) by nia.
        destruct (proj2 (prime_bill m k x ltac:(lia)) (needed m k d x M ltac:(lia) ltac:(nia) G)) as [z Z].
        exists z. rewrite X,Z;ring.
      * intros [x X]. assert (M:0<m) by nia. apply (sufficient m k d (x*extra m k));try nia.
        apply prime_bill;[lia|apply Nat.divide_factor_r].
Qed.
Theorem window_test m k d n : window m k d n k <-> Nat.divide (period m k) d.
Proof. rewrite complete. apply all_moduli. Qed.
Theorem tail_test m k d n : tail m k d n <-> Nat.divide (period m k) d.
Proof. rewrite eventual. apply all_moduli. Qed.
