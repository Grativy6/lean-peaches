(* The original small panel and the 29 certificates. *)
From Stdlib Require Import List ZArith Arith Lia Bool.
Require OddArithmetic.
Require Import PolynomialRows ShortChecks FourSites Witnesses.
Open Scope nat_scope.
Import ListNotations.

Definition menu := list (nat*nat).
Definition tag (s:Stamp) := (residue s,width s).
Definition codes := map tag cases.
Definition looks (k:nat) (r:nat*nat) := Nat.eqb (k mod 2^(snd r)) (fst r).
Definition badge (rs:menu) k := existsb (looks k) rs.
Definition number (rs:menu) w := length (filter (badge rs) (seq 0 (2^w))).

Definition predicts b := (((b mod 32 =?14) || (b mod 32 =?27)) &&
  negb ((b=?59)||(b=?590)||(b=?955)||(b=?1083)||(b=?1979))) ||
  (b=?29)||(b=?1012)||(b=?1053)||(b=?2036).
Definition small := filter predicts (seq 0 (S 2048)).

Lemma common k : badge codes k=true -> shortage k.
Proof.
  unfold codes,badge;rewrite existsb_exists.
  intros [t [H E]]. apply in_map_iff in H. destruct H as [s [<- U]].
  apply (every k s U). unfold looks in E. now apply Nat.eqb_eq in E.
Qed.
Lemma costs : forall q,In q codes -> snd q<=14.
Proof.
  assert (H:forallb (fun r=>snd r<=?14) codes=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in H. intros;apply Nat.leb_le;auto.
Qed.
Lemma repeat14 k : badge codes k=badge codes (k mod (2^14)).
Proof.
  assert (E:forall q,In q codes -> looks k q=looks (k mod (2^14)) q).
  { intros q H. unfold looks.
    assert (L:Nat.divide (2^snd q) (2^14)).
    { change (Nat.divide (2^snd q) (2^14)). apply OddArithmetic.big_dvd,costs;assumption. }
    destruct L as [v V]. pose proof (Nat.div_mod k (2^14) ltac:(apply Nat.pow_nonzero;lia)) as G.
    rewrite V in G at 1.
    replace k with (k mod (2^14)+(k/(2^14)*v)*2^snd q) at 1 by nia.
    rewrite Nat.Div0.mod_add. reflexivity. }
  unfold badge. revert E;generalize codes.
  intros l B. induction l;[reflexivity|]. cbn [existsb]. rewrite (B _ (or_introl eq_refl)),IHl;auto. intros;apply B;now right.
Qed.

(* Faster binary implementation of the very same count over 0..2^w-1. *)
Definition short (p:nat*nat) := (Z.of_nat (fst p), Z.ones (Z.of_nat (snd p))).
Definition select (rs:list (Z*Z)) (z:Z) :=
   existsb (fun e=> Z.eqb (Z.land z (snd e)) (fst e)) rs.
Lemma test_agrees rs k : badge rs k = select (map short rs) (Z.of_nat k).
Proof.
  induction rs as [|[a w] r I];[reflexivity|].
  change (Nat.eqb (k mod 2^w) a || badge r k =
    Z.eqb (Z.land (Z.of_nat k) (Z.ones (Z.of_nat w))) (Z.of_nat a) || select (map short r) (Z.of_nat k)).
  rewrite I,Z.land_ones by lia.
  replace (Z.of_nat k mod 2^Z.of_nat w)%Z with (Z.of_nat (k mod 2^w))
      by (rewrite Nat2Z.inj_mod,Nat2Z.inj_pow;reflexivity).
  f_equal. destruct (Nat.eqb_spec (k mod 2^w) a);[symmetry;apply Z.eqb_eq|symmetry;apply Z.eqb_neq];lia.
Qed.

Fixpoint tally (f:Z->bool) (x:Z) n :=
  match n with O=>O | S i=>let m:=tally f (Z.succ x) i in if f x then S m else m end.
Lemma tally_ok rs x n : length (filter (badge rs) (seq x n))=
  tally (select (map short rs)) (Z.of_nat x) n.
Proof.
  revert x;induction n;intro x;[reflexivity|]. cbn [seq tally filter].
  rewrite test_agrees,<-Nat2Z.inj_succ. destruct (select _ _);cbn [length];now rewrite IHn.
Qed.
Lemma total_codes : number codes 14=975.
Proof. unfold number;rewrite tally_ok;vm_compute;reflexivity. Qed.

Lemma early_match i : i<=2048 -> badge codes i=predicts i.
Proof.
  assert (A:forallb (fun n=>Bool.eqb (select (map short codes) (Z.of_nat n)) (predicts n))
     (seq 0 (S 2048))=true) by (vm_compute;reflexivity).
  intro H. rewrite test_agrees. apply Bool.eqb_true_iff.
  rewrite forallb_forall in A. apply A. apply in_seq;lia.
Qed.

Lemma original_count : length small=127.
Proof. vm_compute;reflexivity. Qed.
Lemma original_different : NoDup small.
Proof. unfold small;apply NoDup_filter,seq_NoDup. Qed.
Lemma interval (f:nat->bool) d b :
    In b (filter f (seq 0 (S d))) -> b<=d /\ f b=true.
Proof.
  rewrite filter_In,in_seq;intros [A B];split;auto;lia.
Qed.
Lemma covers (f:nat->bool) d :
  (forall i,i<=d -> badge codes i=f i) ->
  forall r,In r (filter f (seq 0 (S d))) -> forall k,k mod 2^14=r -> shortage k.
Proof.
  intros A r R k H. destruct (interval f d r R) as [L Y].
  apply common. rewrite repeat14,H,(A _ L). exact Y.
Qed.

Lemma status : length small=127 /\ NoDup small /\
    forall r,In r small -> forall k,k mod 2^14=r -> shortage k.
Proof.
  exact (conj original_count (conj original_different (covers predicts 2048 early_match))).
Qed.
