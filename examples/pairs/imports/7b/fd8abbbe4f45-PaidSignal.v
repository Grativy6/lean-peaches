From Stdlib Require Import ZArith Arith Lia List Bool Ring.
Require Import PolynomialRows SplitRows ThreeCorners Segment FourSums ScanWidth OneSided Roll.
Require ShortChecks ShortPrice.
Open Scope Z_scope.

Lemma strip_factor i t v :
   high (t+depth (fact i)) (C (fact i)*@v) <-> high t v.
Proof.
  assert (N:fact i<>0) by
    (rewrite <-fac_value;pose proof (ShortPrice.positive i);lia).
  split.
  - rewrite !high_iff,scaleE. cbn [x0 x1]. intros [P Q].
    split;apply (strip (fact i) _ t (t+depth (fact i)) N);auto.
  - intros [u H]. destruct (extract _ N) as [w W]. exists (C (2*w+1)*@u).
    rewrite H,concat,ctimes. rewrite W at 1. rewrite ctimes;ring.
Qed.

Definition bill h := (h+depth (fact h))%nat.
Definition shot b a d h := fst (roll (mask (S (bill h))) b a d h).
Lemma true_cost b a d h :
  near (S (bill h)) (signal b a d h) (shot (Z.of_nat b) a d h).
Proof. exact (proj1 (aligned (S (bill h)) b a d h)). Qed.

Definition reserve b e a d h := (Z.of_nat h<=?b) &&
  forallb (ShortChecks.safe e a d h) (seq 1 h).
Lemma reserve_ok b e a d h : reserve (Z.of_nat b) e a d h=true ->
   (h<=b)%nat /\ forall i,(0<i<=h)%nat -> fit e a d h i.
Proof.
  unfold reserve;rewrite Bool.andb_true_iff,Z.leb_le,forallb_forall.
  intros [P Q]. split;[lia|]. intros i I. specialize (Q i ltac:(apply in_seq;lia)).
  unfold ShortChecks.safe in Q. now rewrite Bool.andb_true_iff,!Nat.leb_le in Q.
Qed.

Definition lowbits h z := (Z.land (x0 z) (mask h)=?0) && (Z.land (x1 z) (mask h)=?0).
Lemma lowbits_ok h z : lowbits h z=true <-> high h z.
Proof.
  unfold lowbits,mask. rewrite !Z.land_ones by lia. apply ShortChecks.deep_ok.
Qed.

Definition equal_at b e a d h :=
  let v:=shot b a d h in
  reserve b e a d h && lowbits (bill h) v && negb (lowbits (S (bill h)) v).

Lemma equal_ok k b e a d h :
  ending k b e -> equal_at (Z.of_nat b) e a d h=true -> measured k a d h.
Proof.
  intro E. unfold equal_at. rewrite !Bool.andb_true_iff,
      Bool.negb_true_iff,lowbits_ok.
  intros [[A H] N]. destruct (reserve_ok _ _ _ _ _ A) as [L V].
  apply (transfer _ _ _ _ _ _ E L V).
  assert (R:layer (bill h) (shot (Z.of_nat b) a d h)).
  { apply split_layer;auto. intro D;apply lowbits_ok in D;congruence. }
  pose proof (layer_transport _ _ _ R (true_cost _ _ _ _)) as M.
  destruct (layer_exact _ _ M) as [X Y].
  apply split_layer.
  - apply (proj1 (strip_factor h _ _));exact X.
  - intro T. apply Y. exact (proj2 (strip_factor h _ _) T).
Qed.
Definition lower_at b e a d t :=
  match t with
  | O=>true
  | S h=>reserve b e a d h && lowbits (S (bill h)) (shot b a d h)
  end.
Lemma lower_ok k b e a d t :
  ending k b e -> lower_at (Z.of_nat b) e a d t=true -> high t (sum k a d k).
Proof.
  intro E;destruct t as [|h].
  - intro;rewrite high_iff;split;apply Z.divide_1_l.
  - cbn [lower_at]. rewrite Bool.andb_true_iff,lowbits_ok.
    intros [A H]. destruct (reserve_ok _ _ _ _ _ A) as [L V].
    apply (at_least _ _ _ _ _ _ E L V). apply (proj1 (strip_factor h _ _)).
    change (high (S (bill h)) (signal b a d h)).
    pose proof (true_cost b a d h) as G.
    replace (signal b a d h) with ((signal b a d h-@shot (Z.of_nat b) a d h)+@shot (Z.of_nat b) a d h) at 1 by ring.
    now apply high_add.
Qed.
