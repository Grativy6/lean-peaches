From Stdlib Require Import Arith Bool Lia List PeanoNat.
Require Import Counted.

Lemma even n x : ones (S n) (2*x) = ones n x.
Proof.
 change (2*x mod 2+ones n (2*x/2)=ones n x). parts (2*x) 2.
 replace (2*x mod 2) with 0 by lia. replace (2*x/2) with x by lia. lia.
Qed.
Lemma odd n x : ones (S n) (2*x+1) = ones n x+1.
Proof.
 change ((2*x+1) mod 2+ones n ((2*x+1)/2)=ones n x+1). parts (2*x+1) 2.
 replace ((2*x+1) mod 2) with 1 by lia. replace ((2*x+1)/2) with x by lia. lia.
Qed.
Lemma nil n : ones n 0=0.
Proof. induction n;cbn;auto. Qed.
Lemma step n x : ones n (x+1)<=ones n x+1.
Proof.
 revert x. induction n as [|n ih]; [cbn;lia|].
 intro x. parts x 2. pose (y:=x/2). assert (cases:x=2*y \/ x=2*y+1) by (unfold y;lia).
 destruct cases as [h|h];rewrite h.
 - rewrite even,odd. lia.
 - replace (2*y+1+1) with (2*(y+1)) by lia. rewrite even,odd. specialize (ih y). lia.
Qed.

Lemma power j n : j<n -> ones n (2^j)=1.
Proof.
 revert n. induction j as [|j ih]; intros [|n] h; try lia.
 - change (ones (S n) (2*0+1)=1). rewrite odd,nil. auto.
 - rewrite Nat.pow_succ_r',even. apply ih. lia.
Qed.
Lemma before j n : j<=n -> ones n (2^j-1)=j.
Proof.
 revert n. induction j as [|j ih]; intros n h.
 - apply nil.
 - destruct n; [lia|]. pose proof (Nat.pow_nonzero 2 j ltac:(lia)).
   rewrite Nat.pow_succ_r'. replace (2*2^j-1) with (2*(2^j-1)+1) by lia.
   rewrite odd,ih by lia. lia.
Qed.
Lemma four_divides e : 2<=e -> 2^e mod 4=0 /\ 4<=2^e.
Proof.
 intro h. replace e with ((e-2)+2) by lia. rewrite width. parts (4*2^(e-2)) 4.
 pose proof (Nat.pow_nonzero 2 (e-2) ltac:(lia)). lia.
Qed.
Lemma end_one n x : x mod 4=1 -> ones (S n) x = ones (S n) (x-1)+1.
Proof.
 intro h. parts x 4. pose (a:=2*(x/4)).
 assert (p:x=2*a+1) by (unfold a;lia). rewrite p. replace (2*a+1-1) with (2*a) by lia.
 rewrite even,odd. auto.
Qed.
Lemma long n x : x mod 8=1 -> 1<x ->
    ones (S (S (S n))) (x-1)+2<=ones (S (S (S n))) (x-2).
Proof.
 intros h hi. parts x 8. pose (a:=x/8-1).
 replace (x-1) with (2*(2*(2*(a+1)))) by (unfold a;lia).
 replace (x-2) with (2*(2*(2*a+1)+1)+1) by (unfold a;lia).
 rewrite !even,!odd. pose proof (step n a). lia.
Qed.
Lemma short n x : x mod 8=5 ->
    ones (S (S (S n))) (x-2)=ones (S (S (S n))) x.
Proof.
 intro h. parts x 8. pose (a:=x/8).
 replace (x-2) with (2*(2*(2*a)+1)+1) by (unfold a;lia).
 assert (p:x=2*(2*(2*a+1))+1) by (unfold a;lia).
 rewrite p,!odd,!even,odd. lia.
Qed.

Definition close r a b := a<=b+r /\ b<=a+r.
Definition separated r a b c := ~close (2*r) a b /\ ~close (2*r) a c /\ ~close (2*r) b c.

Lemma joint r a b : close (2*r) a b <-> exists y,close r a y /\ close r b y.
Proof.
 unfold close. split; [intro h;exists (Nat.max (a-r) (b-r))|intros [y h]];lia.
Qed.

Lemma middle n r x : 3<=n -> 1<x ->
  separated r (ones n (offset x)) (ones n (x-1)) (ones n x) <-> r=0 /\ x mod 8=1.
Proof.
 intros lo h. destruct n as [|[|[|n]]]; try lia.
 unfold separated,close,offset. parts x 4. parts x 8.
 destruct (Nat.eqb_spec (x mod 4) 0); [lia|].
 destruct (Nat.eqb_spec (x mod 4) 1) as [a|a]; [|lia].
 pose proof (end_one (S (S n)) x a).
 destruct (Nat.eq_dec (x mod 8) 1) as [u|u].
 - pose proof (long n x u h). lia.
 - pose proof (short n x ltac:(lia)). lia.
Qed.
