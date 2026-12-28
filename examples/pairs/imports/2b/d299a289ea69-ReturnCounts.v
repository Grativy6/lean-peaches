From Stdlib Require Import Arith ZArith Lia.
Require Import PolynomialRows SplitRows FixedCosts SlopeBudget Toggle
  MoveTriple ReadIndex Triples DigitPair Routes Walk CountFour FirstTwo.
Open Scope nat_scope.

Definition cost b t g w := budget b 0 0%Z t g w.
Definition price_at t g w go := 2*(4^t*g)+2*price t g w go.
Definition when (go:bool) t := (go=true -> S t<=41).

Lemma stopped b s y t g w : live b s y false -> s<41 ->
    budget b s y t g w (price t g w false).
Proof.
  intros L D. destruct t;[apply remaining|].
  destruct (routes b s y false L D) as [c [l [q [a [V [E R]]]]]].
  destruct (all_four _ _ _ _ V) as [N T].
  assert (no:forall i,i<4 -> forall p h,plan c l q a i<>carry p h).
  { pose proof (T 0 1 1) as Q. rewrite <-E in Q. unfold total4,CountFour.cost in Q.
    intros [|[|[|[|i]]]] I p h J;try lia;rewrite J in Q;destruct h;cbn [weight] in Q;lia. }
  rewrite <-E in T. cbn [price]. rewrite <- (T (4^t*g) 0 0). apply four. intros i I. unfold CountFour.cost.
  pose proof (R i (N i I)) as A. specialize (no i I).
  destruct (plan c l q a i) as [| |p h|].
  - destruct A as [F B]. exists (fun _=>g). split;[|apply constant].
    intros j J. exists missing;split;[apply lose;split;auto|easy].
  - destruct A as [F B]. exists (fun _=>0). split;[|rewrite constant,Nat.mul_0_r;easy].
    intros j J. exists parted;split;[apply divide;split;auto|easy].
  - exfalso;apply (no p h);easy.
  - contradiction.
Qed.

Theorem initial_count b go t g w :
   (forall i,i<4 -> rule (append b 0 i) 0 0%Z (first_action go i)) ->
   when go t -> cost b (S t) g w (price_at t g w go).
Proof.
  intros H D. set (z:=fun i=>weight (4^t*g) (price t g w false) (price t g w true) (first_action go i)).
  replace (price_at t g w go) with (z 0+z 1+z 2+z 3) by
    (destruct go;unfold price_at,z;cbn [first_action weight];lia).
  apply four. intros i I. specialize (H i I). unfold z.
  destruct (first_action go i) as [| |b0 b1|] eqn:E.
  - destruct H as [F B]. exists (fun _=>g). split;[|apply constant].
    intros j J. exists missing;split;[apply lose;split;auto|easy].
  - destruct i as [|[|[|[|i]]]];try discriminate;lia.
  - assert (b1=go) by (destruct i as [|[|[|[|i]]]];try discriminate;try lia;inversion E;easy).
    subst b1. assert (apply_next: forall y,live (append b 0 i) 1 y go ->
       budget (append b 0 i) 1 y t g w (price t g w go)).
    { intros y Y. destruct go;[apply account;[auto|apply D;auto]|apply stopped;auto;lia]. }
    destruct b0;destruct H as [L [R A]];specialize (apply_next _ A);
      destruct apply_next as [f [P U]];exists f;split;try (destruct go;exact U);
      intros j J;destruct (P j J) as [v [V W]];exists v;split;
      [apply east;[split;auto|auto]|auto|apply west;[split;auto|auto]|auto].
  - contradiction.
Qed.


Lemma next_power t g : 4^(S t)*g=4*(4^t*g).
Proof. rewrite Nat.pow_succ_r',Nat.mul_assoc. easy. Qed.
Lemma solved t g w :
  3*price (S t) g w true+4*g=10*(4^t*g)+6*w.
Proof.
  induction t.
  - cbn [price]. rewrite Nat.pow_0_r;lia.
  - change (3*(2*(4^(S t)*g)+(2*(4^t*g)+0+price (S t) g w true))+4*g=10*(4^(S t)*g)+6*w).
    rewrite next_power. lia.
Qed.
Theorem odd_case t g w : 2<=t ->
   exists z, cost 59 t g w z /\ 4*z=3*(4^t*g).
Proof.
  destruct t as [|[|t]];intro T;try lia.
  exists (price_at (S t) g w false). split.
  - apply initial_count;[apply open_cases|intros H;discriminate].
  - unfold price_at. cbn [price]. rewrite !next_power. lia.
Qed.
Theorem even_case t g w : 2<=t<=41 ->
   exists z, cost 78 t g w z /\ 12*z+32*g=11*(4^t*g)+48*w.
Proof.
  destruct t as [|[|t]];intro T;try lia.
  exists (price_at (S t) g w true). split.
  - apply initial_count;[apply open_cases|unfold when;lia].
  - unfold price_at. rewrite !next_power. pose proof (solved t g w). lia.
Qed.

Theorem ten t : 2<=t<=41 ->
   cost 59 t 0 1 0 /\ (exists u,cost 59 t 1 0 u /\ 4*u=3*4^t) /\
   cost 78 t 0 1 4 /\ (exists v,cost 78 t 1 0 v /\ 12*v+32=11*4^t).
Proof.
  intros H. destruct (odd_case t 0 1 ltac:(lia)) as [j [P X]],
    (odd_case t 1 0 ltac:(lia)) as [u [Q Y]], (even_case t 0 1 H) as [i [R Z0]],
    (even_case t 1 0 H) as [v [S0 V]].
  replace j with 0 in P by lia. replace i with 4 in R by lia.
  split;[assumption|]. split;[exists u;split;auto;lia|]. split;[assumption|].
  exists v;split;auto;lia.
Qed.
