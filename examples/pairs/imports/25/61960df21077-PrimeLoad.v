(* A period must pay for m and every relevant prime power through k.
   Use the same elementary primes and binomials as Room B's FlatRoster. *)
From Stdlib Require Import PeanoNat Arith Lia.
Require Import Columns.
Require DeeperRows FlatRoster RowScale.
Module D := DeeperRows.
Module F := FlatRoster.

Definition toll m k x :=
  forall p j, D.prime p -> Nat.divide p m -> p^j<=k -> Nat.divide (p^j) x.

Lemma nonzero d n : 0<n -> Nat.divide d n -> 0<d.
Proof. intros P [v V];nia. Qed.
Lemma apart a b : 0<a ->
  (forall p,D.prime p->Nat.divide p a->Nat.divide p b->False) -> Nat.gcd a b=1.
Proof.
  intros P H. pose proof (nonzero _ _ P (Nat.gcd_divide_l a b)).
  destruct (Nat.lt_ge_cases 1 (Nat.gcd a b)) as [L|L];[exfalso|lia].
  destruct (D.prime_factor _ L) as [p [A B]]. apply (H p A).
  - eapply Nat.divide_trans;[exact B|apply Nat.gcd_divide_l].
  - eapply Nat.divide_trans;[exact B|apply Nat.gcd_divide_r].
Qed.
Lemma power_apart p n j : D.prime p -> ~Nat.divide p n -> Nat.gcd (p^j) n=1.
Proof.
  intros A N. pose proof (proj1 A).
  apply apart;[pose proof (Nat.pow_nonzero p j ltac:(lia));lia|].
  intros q B Q X. apply (D.primePower _ _ _ B) in Q.
  destruct (proj2 A q Q) as [T|E];[pose proof (proj1 B);lia|subst q;contradiction].
Qed.

Lemma marked d i : 0<d -> 0<i -> d*F.bin (d-1) (i-1)=i*F.bin d i.
Proof.
  intros H P. destruct d,i;try lia. rewrite Nat.sub_1_r,Nat.sub_1_r.
  symmetry. apply F.count.
Qed.
Lemma previous m k d p (A:0<d) (R:D.prime p) (P:Nat.divide p m) (G:gone m k d) :
   forall i, i<=k -> ~Nat.divide p (F.bin (d-1) i).
Proof.
  intros i I. induction i as [|i ih].
  - rewrite F.left. now apply F.noUnit.
  - intro E. apply (ih ltac:(lia)).
    pose proof (Nat.divide_trans _ _ _ P (G (S i) ltac:(lia))) as H.
    replace d with (S (d-1)) in H by lia. rewrite F.next,Nat.add_comm in H.
    exact (Nat.divide_add_cancel_r _ _ _ E H).
Qed.

Lemma needed m k d x (H:0<m) (A:0<d) (M:d=m*x) (G:gone m k d) : toll m k x.
Proof.
  intros p j R P J. pose proof (proj1 R).
  assert (I:0<p^j) by (pose proof (Nat.pow_nonzero p j ltac:(lia));lia).
  set (i:=p^j) in *. destruct (G i ltac:(lia)) as [v V].
  pose proof (marked d i A I) as K.
  apply (Nat.gauss _ (F.bin (d-1) (i-1))).
  - exists v. apply (proj1 (Nat.mul_cancel_l _ _ m ltac:(lia))).
    rewrite V in K. rewrite M in K at 1. nia.
  - apply power_apart;[assumption|]. exact (previous _ _ _ p A R P G (i-1) ltac:(lia)).
Qed.

Lemma peel n p (P:1<p) : 0<n -> exists e r, n=p^e*r /\ ~Nat.divide p r.
Proof.
  induction n as [n ih] using lt_wf_ind. intro L.
  destruct (Nat.eq_dec (n mod p) 0) as [E|E].
  - apply Nat.Lcm0.mod_divide in E as [j J].
    destruct (ih j ltac:(nia) ltac:(nia)) as (e&r&A&H).
    exists (S e),r. split;[|exact H]. rewrite Nat.pow_succ_r',J,A. ring.
  - exists 0,n. split;[now rewrite Nat.pow_0_r,Nat.mul_1_l|now rewrite <-Nat.Lcm0.mod_divide].
Qed.

(* After gcd cancellation no prime of m can remain in the denominator.
   Otherwise one more copy of that prime was already paid for. *)
Lemma residual m k x i g z (M:0<m) (P:0<i<=k) (T:toll m k x)
    (G:g=Nat.gcd i x) (I:i=z*g) : Nat.gcd m z=1.
Proof.
  apply apart;[assumption|]. intros p B Dm Z.
  destruct (peel g p (proj1 B) ltac:(nia)) as (e&r&G0&N).
  assert (D:Nat.divide (p^(S e)) i).
  { destruct Z as [a A]. exists (a*r). rewrite I,A,G0,Nat.pow_succ_r'. ring. }
  assert (L:p^(S e)<=k) by (pose proof (Nat.divide_pos_le _ _ (proj1 P) D);lia).
  pose proof (Nat.gcd_greatest _ _ _ D (T _ _ B Dm L)) as E.
  rewrite <-G in E. destruct E as [v V]. apply N. exists v.
  assert (Q:p^e<>0) by (apply Nat.pow_nonzero;pose proof (proj1 B);lia).
  apply (proj1 (Nat.mul_cancel_l _ _ _ Q)). rewrite <-G0,V,Nat.pow_succ_r'. ring.
Qed.

Lemma sufficient m k d x (M:0<m) (A:0<d) (E:d=m*x) (T:toll m k x) : gone m k d.
Proof.
  intros i P. set (g:=Nat.gcd i x).
  destruct (Nat.gcd_divide_l i x) as [z Z],(Nat.gcd_divide_r i x) as [w W].
  fold g in Z,W. assert (Q:g<>0) by nia.
  apply (Nat.gauss m z).
  - exists (w*F.bin (d-1) (i-1)). apply (proj1 (Nat.mul_cancel_l _ _ _ Q)).
    pose proof (marked d i A (proj1 P)) as H.
    rewrite E in H at 1. rewrite W in H. rewrite Z in H at 2. nia.
  - exact (residual m k x i g z M P T eq_refl Z).
Qed.
