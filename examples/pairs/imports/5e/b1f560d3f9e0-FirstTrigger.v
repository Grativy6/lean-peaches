(* Round up to the first row satisfying the mask. The higher part is
   computed once, then a lower digit is appended to it. *)
From Stdlib Require Import Arith ZArith PeanoNat Lia.
Require Import PublicCounter TwinLag OddSpacing WorstStart TriggerDigits.

Fixpoint above b x r :=
  match b with
  | O=>x
  | S j=>let y:=above j (x/2) (r/2) in
       2*y + (if Nat.eqb y (x/2) then Nat.max (x mod 2) (r mod 2) else r mod 2)
  end.

Lemma split_two x : x=2*(x/2)+x mod 2 /\ x mod 2<2.
Proof. split;[apply Nat.div_mod|apply Nat.mod_upper_bound];lia. Qed.

Theorem least b : forall x r,r<pow b ->
    x<=above b x r /\ contains (above b x r) r /\
    forall z,x<=z -> contains z r -> above b x r<=z.
Proof.
  induction b as [|b ih];intros x r R.
  - change (r<1) in R. replace r with 0 by lia. cbn [above]. split;[lia|split;[|intros;lia]].
    intro j. unfold digit. rewrite Nat.Div0.div_0_l. apply Nat.le_0_l.
  - change (r<2*pow b) in R. pose proof (split_two x) as X. pose proof (split_two r) as A.
    destruct (ih (x/2) (r/2) ltac:(lia)) as [G [I H]].
    cbn [above]. set (y:=above b (x/2) (r/2)) in *.
    set (v:=if y=?x/2 then Nat.max (x mod 2) (r mod 2) else r mod 2).
    assert (V:r mod 2<=v<2) by (unfold v;destruct (Nat.eqb_spec y (x/2));lia).
    split;[unfold v;destruct (Nat.eqb_spec y (x/2));lia|split].
    + apply split. pose proof (split_two (2*y+v)) as W.
      replace ((2*y+v)/2) with y by lia. split;[lia|assumption].
    + intros z L C. apply split in C. pose proof (split_two z) as Z.
      specialize (H (z/2) ltac:(lia) (proj2 C)).
      unfold v. destruct (Nat.eqb_spec y (x/2));lia.
Qed.

Definition offset m k n :=
  let x:=n+pow m-1 in above (S m) x (k-block m)-x.

Theorem earliest m a k n t u (lo:block m<=k) (hi:k<2*block m) (active:2<=t mod 4) :
    let j:=offset m k n in let q:=space m a u in
    j<=k-block m /\ ~fits k (n+j) q t (2*a+3) /\
    forall i,i<j -> fits k (n+i) q t (2*a+3).
Proof.
  intros j q. pose proof (power m) as P.
  set (x:=n+pow m-1). set (r:=k-block m).
  destruct (least (S m) x r ltac:(unfold r,block in *;lia)) as [G [Y B]].
  assert (A:forall i,n+i+pow m-1=x+i) by (unfold x;intros;lia).
  assert (M:forall i, contains (n+i+pow m-1) r -> j<=i).
  { intros i C. rewrite A in C. specialize (B (x+i) ltac:(lia) C).
    change (above (S m) x r-x<=i). lia. }
  split;[|split].
  - destruct (proj2 (exact_window m a k t u n r lo hi)
      (conj active (Nat.le_refl r)) n (Nat.le_refl n)) as (i&I&D).
    apply (Nat.le_trans _ i _);[apply M;exact (proj2 (proj1 (flips m a (n+i) k t u lo hi) D))|exact I].
  - apply (proj2 (flips m a (n+j) k t u lo hi)). split;[exact active|].
    rewrite A. replace (x+j) with (above (S m) x r) by (unfold j,offset,r,x in *;lia). exact Y.
  - intros i L. destruct (Z.eq_dec (difference k (n+i) q t mod unit (2*a+3)) 0) as [E|E].
    + apply Z.mod_divide;[pose proof (positive (2*a+3));lia|assumption].
    + exfalso. assert (F:~fits k (n+i) q t (2*a+3)).
      { intro W. apply E. apply Z.mod_divide;[pose proof (positive (2*a+3));lia|exact W]. }
      specialize (M i (proj2 (proj1 (flips m a (n+i) k t u lo hi) F))). lia.
Qed.
