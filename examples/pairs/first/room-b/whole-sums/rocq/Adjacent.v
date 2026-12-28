From Stdlib Require Import Arith PeanoNat Lia Bool.

Fixpoint read (fuel n:nat) :=
  match fuel with
  | 0 => 0
  | S f =>
    if n=?0 then 0 else if n mod 2=?0 then read f (n/2) else (n/2) mod 2
  end.
Definition signal (n:nat) := read n n.

Lemma stable f n (enough:n<=f) : read f n=signal n.
Proof.
  revert f enough. induction n as [n ih] using lt_wf_ind. intros f enough.
  destruct n as [|n];[destruct f;reflexivity|].
  destruct f as [|f];[lia|]. unfold signal. cbn [read].
  destruct (S n mod 2=?0);[|reflexivity].
  pose proof (Nat.div_mod (S n) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (S n) 2 ltac:(lia)).
  rewrite (ih (S n/2) ltac:(lia) f ltac:(lia)),(ih (S n/2) ltac:(lia) n ltac:(lia)).
  reflexivity.
Qed.

Lemma step n : signal n=if n=?0 then 0 else
      if n mod 2=?0 then signal (n/2) else (n/2) mod 2.
Proof.
  rewrite <-(stable (S n) n ltac:(lia)). cbn [read].
  pose proof (Nat.div_mod n 2 ltac:(lia)).
  rewrite (stable n (n/2) ltac:(lia)). reflexivity.
Qed.

Lemma twice x : signal (2*x)=signal x.
Proof.
  destruct (Nat.eq_dec x 0) as [->|ne];[reflexivity|].
  rewrite step. destruct (Nat.eqb_spec (2*x) 0);[lia|].
  replace (2*x) with (x*2) by lia. rewrite Nat.Div0.mod_mul,Nat.div_mul by lia. reflexivity.
Qed.

Lemma strip r x : signal (2^r*x)=signal x.
Proof.
  induction r.
  - rewrite Nat.pow_0_r,Nat.mul_1_l;reflexivity.
  - rewrite Nat.pow_succ_r',<-Nat.mul_assoc,twice,IHr. reflexivity.
Qed.

Theorem one r : signal (2^r)=0.
Proof. pose proof (strip r 1) as h. rewrite Nat.mul_1_r in h. exact h. Qed.
Theorem pair r : signal (2^r+2^(r+1))=1.
Proof.
  replace (r+1) with (S r) by lia. rewrite Nat.pow_succ_r'.
  replace (2^r+2*2^r) with (2^r*3) by lia. apply strip.
Qed.

Lemma shifted x k : (x+2^(k+2)) mod 2=x mod 2 /\
    (x+2^(k+2))/2=x/2+2^(k+1) /\ ((x+2^(k+2))/2) mod 2=(x/2) mod 2.
Proof.
  replace (k+2) with (S (k+1)) by lia.
  replace (k+1) with (S k) by lia. rewrite !Nat.pow_succ_r'.
  pose proof (Nat.div_mod x 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
  assert (u:(x+2*(2*2^k))/2=x/2+2*2^k).
  { symmetry. apply Nat.div_unique with (r:=x mod 2);lia. }
  rewrite u. split.
  - replace (2*(2*2^k)) with ((2*2^k)*2) by lia. apply Nat.Div0.mod_add.
  - split;[reflexivity|]. replace (2*2^k) with (2^k*2) by lia. apply Nat.Div0.mod_add.
Qed.

Theorem eventually_single b r (late:b+2<=r) : signal (b+2^r)=signal b.
Proof.
  revert r late. induction b as [b ih] using lt_wf_ind. intros r late.
  destruct (Nat.eq_dec b 0) as [->|ne];[apply one|].
  set (k:=r-2). replace r with (k+2) by (unfold k;lia).
  destruct (shifted b k) as [same [div mod2]].
  destruct (Nat.eq_dec (b mod 2) 0) as [even|odd].
  - pose proof (Nat.div_mod b 2 ltac:(lia)).
    replace (b+2^(k+2)) with (2*(b/2+2^(k+1))) by
      (replace (k+2) with (S (k+1)) by lia;rewrite Nat.pow_succ_r';lia).
    rewrite twice,ih by (unfold k;lia).
    rewrite <-(twice (b/2)). replace (2*(b/2)) with b by lia. reflexivity.
  - rewrite (step (b+2^(k+2))),(step b),same,mod2.
    destruct (Nat.eqb_spec (b mod 2) 0);[lia|].
    destruct (Nat.eqb_spec b 0);[lia|].
    destruct (Nat.eqb_spec (b+2^(k+2)) 0);[lia|reflexivity].
Qed.

Theorem all_patterns B r (late:B+2<=r) :
    forall b,b<=B->signal (b+2^r)=signal b.
Proof. intros b h. apply eventually_single;lia. Qed.

Theorem never_together (T:nat->Prop)
    (run:forall k L,exists a,k<=a /\ forall i,a<=i -> i<a+L -> T i) :
    forall k,exists i,k<=i /\ T i /\ T (i+1) /\ signal (2^i+2^(i+1))<>signal 0.
Proof.
  intro k. destruct (run k 2) as [a [p q]].
  exists a. split;[assumption|]. split;[apply q;lia|]. split;[apply q;lia|].
  rewrite pair. discriminate.
Qed.
