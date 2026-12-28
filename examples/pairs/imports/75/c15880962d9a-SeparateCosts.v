(* Fix one precision while changing the other. *)
From Stdlib Require Import Arith PeanoNat List ZArith Lia Bool.
Require Import PriceKit Roster.

Lemma narrows k b y n : shows k (S b) y n -> shows k b y n.
Proof.
  unfold shows,reading,cap,PublicCounter.pow.
  replace (2^S b) with (2^b*2) by (rewrite Nat.pow_succ_r';lia).
  assert (F:forall r,r mod (2^b*2) mod 2^b=r mod 2^b).
  { intro r. rewrite Nat.Div0.mod_mul_r, (Nat.mul_comm (2^b)),
      Nat.Div0.mod_add,Nat.Div0.mod_mod. reflexivity. }
  intro H. rewrite <-(F (BinaryRows.count n k)),<-(F y),H. reflexivity.
Qed.

Theorem public k b d y (P:0<k) : size k (S b) d y<=size k b d y.
Proof.
  destruct (possible_spec k b d y P) as [_ [S0 _]].
  destruct (possible_spec k (S b) d y P) as [D [_ V]].
  unfold size. apply NoDup_incl_length;[exact D|].
  intros x I. destruct (V x I) as (n&H&<-). apply S0. now apply narrows.
Qed.
Theorem future k b d y (P:0<k) : size k b d y<=size k b (S d) y<=2*size k b d y.
Proof.
  destruct (possible_spec k b d y P) as [U [L R]].
  destruct (possible_spec k b (S d) y P) as [D [A B]]. unfold size.
  split.
  - rewrite <- (length_map (fun x=>x mod span k d) (possible k b (S d) y)).
    apply NoDup_incl_length;[exact U|]. intros x I.
    destruct (R x I) as (n&H&<-). apply in_map_iff.
    exists (n mod span k (S d)). split;[apply span_normal;lia|now apply A].
  - set (xs:=possible k b d y).
    replace (2*length xs) with (length (xs++map (fun x=>x+span k d) xs))
      by (rewrite length_app,length_map;lia).
    apply NoDup_incl_length;[exact D|]. intros x I.
    destruct (B x I) as (n&H&<-). apply in_app_iff.
    destruct (pair k d n) as [E|E];rewrite E.
    + left;now apply L.
    + right;apply in_map_iff. exists (n mod span k d). split;[reflexivity|now apply L].
Qed.

Theorem price k b d y c (P:0<k) (T:0<d) :
   (cost k b d y c -> cost k (S b) d y c) /\
   (cost k b (S d) y c -> cost k b d y c) /\
   (cost k b d y c -> cost k b (S d) y (S c)).
Proof.
  pose proof (public k b d y P) as A. pose proof (future k b d y P) as B.
  rewrite !size_test by lia. unfold size in *. change (cap (S c)) with (2*cap c). lia.
Qed.
