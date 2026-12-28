(* Scan the word from the low end. The final comparison may use
   fewer than eighteen digits because only an overlap is observable. *)
From Stdlib Require Import List Arith ZArith Lia Bool.
Open Scope Z_scope.
Open Scope bool_scope.

Definition tag (j:Z) := if j =? 0 then 85457 else 20105.
Definition span d i := Z.min d (Z.max 0 (8285-i)).
Definition agrees x y d i := (x/2^i) mod 2^(span d i)=y mod 2^(span d i).

Fixpoint scan (n:nat) (x:Z) : bool :=
  match n with
  | O => true
  | S k => let mask:= Z.ones (Z.min 18 (Z.of_nat n+7)) in
    let val:=Z.land x mask in
    negb (val =? Z.land 85457 mask) && negb (val =? Z.land 20105 mask) && scan k (Z.div2 x)
  end.

Lemma monotone a b x y (ok:0<=a<=b) (eq:x mod 2^b=y mod 2^b) :
    x mod 2^a=y mod 2^a.
Proof.
  assert (pay:(2^a|2^b)).
  { replace b with (b-a+a) by lia. rewrite Z.pow_add_r by lia. apply Z.divide_factor_r. }
  rewrite <- (Z.mod_mod_divide x _ _ pay),<- (Z.mod_mod_divide y _ _ pay),eq.
  reflexivity.
Qed.

Lemma less x y d e i (small:0<=d<=e) (full:agrees x y e i) : agrees x y d i.
Proof.
  unfold agrees,span in *. eapply monotone;[|exact full];lia.
Qed.

Lemma scan_ok n x (good:scan n x=true) :
  forall i j,0<=i<Z.of_nat n -> 0<=j<2 ->
    let p:=Z.min 18 (Z.of_nat n+7-i) in
    (x/2^i) mod 2^p<>tag j mod 2^p.
Proof.
  revert x good. induction n as [|n ih];intros x good i j addr two p.
  - lia.
  - cbn [scan] in good. rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_neq in good.
    destruct good as [[even odd] more].
    destruct (Z.eq_dec i 0) as [->|nz].
    + unfold p. rewrite Z.sub_0_r,Z.pow_0_r,Z.div_1_r.
      rewrite !Z.land_ones in even,odd by lia.
      assert (j=0 \/ j=1) by lia.
      destruct H as [-> | ->];exact even||exact odd.
    + specialize (ih _ more (i-1) j ltac:(lia) two).
      unfold p. cbn zeta in ih. rewrite Z.div2_div,Z.div_div in ih by
          (try lia;apply Z.pow_pos_nonneg;lia).
      replace (2*2^(i-1)) with (2^i) in ih by
        (rewrite <-Z.pow_succ_r by lia;replace (Z.succ (i-1)) with i by lia;reflexivity).
      replace (Z.of_nat n+7-(i-1)) with (Z.of_nat (S n)+7-i) in ih by lia.
      exact ih.
Qed.

Definition safe (x:Z) := scan (Z.to_nat 8278) x.

Theorem safe_ok x (ok:safe x=true) j i (small:0<=j<2) (cut:0<=i<8278) :
    ~agrees x (tag j) 18 i.
Proof.
  unfold safe in ok. unfold agrees,span.
  specialize (scan_ok _ _ ok i j ltac:(rewrite Z2Nat.id;lia) small) as result.
  cbn zeta in result. rewrite Z2Nat.id in result by lia.
  replace (Z.max 0 (8285-i)) with (8278+7-i) by lia;exact result.
Qed.
