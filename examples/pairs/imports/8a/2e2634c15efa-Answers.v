(* The same eventual exact-count predicate for every tested position.
   Keep the large starts as binary integers during certificate reduction. *)
From Stdlib Require Import List Arith ZArith Lia Bool.
Require Import FourSites AllDigits WhyTwo FourScreens.
Open Scope nat_scope.

Definition complete s := forall i, i<44 -> count (s+i) 0.
Definition atIndex base i d :=
  forall k, Z.of_nat k=(base+Z.of_nat i)%Z -> count k d.
Lemma apply_entry base i d plan :
  confirms (base+Z.of_nat i)%Z d plan=true -> atIndex base i d.
Proof.
  intros T k K. apply (certified _ _ plan);now rewrite K.
Qed.
Definition segment base a b := forall j,a<=j<b -> atIndex base j 0.
Lemma one base i plan :
  confirms (base+Z.of_nat i)%Z 0 plan=true -> segment base i (S i).
Proof.
  intros H j J. replace j with i by lia;exact (apply_entry _ _ _ _ H).
Qed.
Lemma append base a b c : segment base a b -> segment base b c -> segment base a c.
Proof.
  intros P Q j J. destruct (lt_dec j b);[apply P|apply Q];lia.
Qed.
Lemma scan s base : Z.of_nat s=base -> segment base 0 44 -> complete s.
Proof.
  intros E H i L. apply (H i ltac:(lia));rewrite Nat2Z.inj_add,E;reflexivity.
Qed.
Lemma enter s base : Z.of_nat s=base -> atIndex base 17 2 -> count (s+17) 2.
Proof. intros E H. apply H;now rewrite Nat2Z.inj_add,E. Qed.

Lemma incompatible s : count (s+17) 2 -> ~complete s.
Proof.
  intros [x X] G. destruct (G 17 ltac:(lia)) as [y Y].
  destruct (X (x+y) ltac:(lia)) as [r [A [B C]]].
  destruct (Y (x+y) ltac:(lia)) as [t [M [N P]]].
  assert (S:incl t r).
  { intros z T;apply B,N,T. }
  pose proof (NoDup_incl_length M S);lia.
Qed.

Lemma select a b c d :
  Z.of_nat a=ref -> Z.of_nat b=zero -> Z.of_nat c=first -> Z.of_nat d=fifth ->
  complete a -> count (b+17) 2 -> count (c+17) 2 -> complete d ->
  forall take, decides a b c d complete take <-> adequate take.
Proof.
  intros A B C D T U V W f. split.
  - exact (need _ _ _ _ _ _ A B C D T (incompatible _ U) (incompatible _ V) W).
  - exact (enough _ _ _ _ _ _ A B C D T (incompatible _ U) (incompatible _ V) W).
Qed.

Lemma width_iff q : adequate (fun i=>i<?q) <-> 139<=q.
Proof.
  unfold adequate;rewrite Nat.ltb_lt;split;[intros [T _];lia|].
  intro L. split;[lia|]. exists 85. split;[now left|apply Nat.ltb_lt;lia].
Qed.
