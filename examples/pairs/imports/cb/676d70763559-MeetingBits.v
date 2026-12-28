From Stdlib Require Import Arith PeanoNat Lia ZArith Bool.
Require Import FoldBack.
Open Scope nat_scope.

Definition family a := a=138 \/ a=394 \/ a=650.
Definition start (a r:nat) : Z :=
  if Nat.eqb a 138 then (if Nat.eqb r 0 then 518222%Z else 6203%Z)
  else if Nat.eqb a 394 then (if Nat.eqb r 0 then 122318%Z else 402363%Z)
  else (if Nat.eqb r 0 then 234062%Z else 290875%Z).
Definition code a r x :=
  family a /\ (Z.of_nat x mod 524288=start a r)%Z.
Definition last a b :=
  if (a=?138) && (b=?394) then 10
  else if xorb (a=?394) (b=?394) then 9 else 7.
Definition shape A n p := 3<=p /\ p<n /\ A+2^p=2^n+2.
Definition compatible A d x y := A<2^d /\ (exists n p,shape A n p) /\ paired A d x y.

Lemma limits a b : 7<=last a b<=10.
Proof.
  unfold last. destruct (a=?138),(b=?394),(a=?394);simpl;lia.
Qed.

Lemma reduce19 e x (le:e<=19) :
    Z.of_nat (x mod 2^e)=(Z.of_nat x mod 524288 mod 2^Z.of_nat e)%Z.
Proof.
  rewrite Nat2Z.inj_mod,Nat2Z.inj_pow.
  change (Z.of_nat 2) with 2%Z.
  pose proof (Z.div_mod (Z.of_nat x) 524288 ltac:(lia)) as eq.
  assert (factor:(524288=2^(19-Z.of_nat e)*2^Z.of_nat e)%Z).
  { rewrite <-Z.pow_add_r by lia. rewrite Z.sub_add. reflexivity. }
  replace (Z.of_nat x) with
    (Z.of_nat x mod 524288+
     (Z.of_nat x /524288*2^(19-Z.of_nat e))*2^Z.of_nat e)%Z at 1 by
    (rewrite <-Z.mul_assoc,<-factor;nia).
  rewrite Z.mod_add by (apply Z.pow_nonzero;lia). reflexivity.
Qed.

Lemma sum_residue e a b x y (le:e<=19) (ev:code a 0 x) (od:code b 1 y) :
    paired 10 e x y <-> ((start a 0+start b 1) mod 524288 mod 2^Z.of_nat e =
                           9 mod 524288 mod 2^Z.of_nat e)%Z.
Proof.
  unfold paired. rewrite <-Nat2Z.inj_iff, !reduce19 by assumption.
  rewrite Nat2Z.inj_add,Z.add_mod by lia. rewrite (proj2 ev),(proj2 od).
  reflexivity.
Qed.

Lemma residue a b x y (ev:code a 0 x) (od:code b 1 y) :
   paired 10 (last a b) x y /\ ~paired 10 (S (last a b)) x y.
Proof.
  pose proof (limits a b). rewrite (sum_residue (last a b) a b x y ltac:(lia) ev od).
  rewrite (sum_residue (S (last a b)) a b x y ltac:(lia) ev od).
  destruct ev as [[ -> | [ -> | -> ] ] _], od as [[ -> | [ -> | -> ] ] _];
    vm_compute;split;first [reflexivity|discriminate].
Qed.

Lemma length_iff d a b x y (ev:code a 0 x) (od:code b 1 y) :
   paired 10 d x y <-> d<=last a b.
Proof.
  destruct (residue _ _ _ _ ev od) as [ok fail]. unfold paired in *.
  split.
  - intro h. destruct (le_dec d (last a b));[assumption|].
    exfalso;apply fail. eapply low;[exact h|lia].
  - intro h. eapply low;[exact ok|assumption].
Qed.

Lemma fixed A n p d x y (s:shape A n p) (inside:A<2^d) (pair:paired A d x y)
   (t:paired 10 7 x y) : A=10 /\ 4<=d.
Proof.
  destruct s as [a [b c]].
  assert (e:2^(S p)<=2^n) by (apply Nat.pow_le_mono_r;lia).
  rewrite Nat.pow_succ_r' in e.
  assert (f:2^3<=2^p) by (apply Nat.pow_le_mono_r;lia).
  change (8<=2^p) in f.
  assert (depth:4<=d).
  { destruct (le_dec 4 d);[assumption|]. pose proof (Nat.pow_le_mono_r 2 d 3 ltac:(lia) ltac:(lia)).
    change (2^3) with 8 in *. lia. }
  assert (res:(x+y) mod 16=(A-1) mod 16) by (apply (low d 4);auto).
  assert (fix4:(x+y) mod 16=9) by (apply (low 7 4 (x+y) 9);auto;lia).
  pose proof (Nat.div_mod (A-1) 16 ltac:(lia)).
  assert (mult:forall i j,j<=i->exists k,2^i=2^j*k).
  { intros i j l. exists (2^(i-j)). rewrite <-Nat.pow_add_r. f_equal. lia. }
  assert (hp:p=3).
  { destruct (Nat.eq_dec p 3);[auto|].
    destruct (mult n 4 ltac:(lia)),(mult p 4 ltac:(lia)).
    change (2^4) with 16 in *. lia. }
  subst p. change (2^3) with 8 in *.
  destruct (Nat.eq_dec n 4) as [->|ne].
  - change (2^4) with 16 in *. lia.
  - destruct (mult n 5 ltac:(lia)). change (2^5) with 32 in *.
    assert (h:5<=d).
    { destruct (le_dec 5 d);[assumption|].
      pose proof (Nat.pow_le_mono_r 2 d 4 ltac:(lia) ltac:(lia)).
      pose proof (Nat.pow_le_mono_r 2 5 n ltac:(lia) ltac:(lia)).
      change (2^4) with 16 in *. change (2^5) with 32 in *. lia. }
    assert ((x+y) mod 32=(A-1) mod 32) by (apply (low d 5);auto).
    assert ((x+y) mod 32=9) by (apply (low 7 5 (x+y) 9);auto;lia).
    pose proof (Nat.div_mod (A-1) 32 ltac:(lia)). lia.
Qed.

Theorem window a b x y A d (ev:code a 0 x) (od:code b 1 y) :
    compatible A d x y <-> A=10 /\ 4<=d /\ d<=last a b.
Proof.
  split.
  - intros [inside [[n [p s]] pair]].
    assert (t:paired 10 7 x y) by
      (apply (proj2 (length_iff 7 _ _ _ _ ev od));apply limits).
    destruct (fixed A n p d x y s inside pair t) as [-> z].
    split;[auto|split;[auto|apply (proj1 (length_iff _ _ _ _ _ ev od));assumption]].
  - intros [-> [p q]]. split.
    + pose proof (Nat.pow_le_mono_r 2 4 d ltac:(lia) p). change (2^4) with 16 in *. lia.
    + split;[exists 4,3;unfold shape;cbn;lia|]. apply (proj2 (length_iff _ _ _ _ _ ev od));auto.
Qed.
