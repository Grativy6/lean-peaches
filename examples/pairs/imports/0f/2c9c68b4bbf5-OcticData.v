(* Check the 11 fixed factors and 21 correction pairs. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
Require Import LiftBits WordRows LocalSamples LiftRoots Denominators IntegerForms Canonical53
  Partners ClearFactors Generators53 Decode53 LocalExclusion AtLimits.
Import ListNotations.
Open Scope Z_scope.

Definition table := list (pol * pol * Z).
Definition other (l:table) j := snd (fst (nth j l ([],[],0))).
Definition order (l:table) j := snd (nth j l ([],[],0)).
Definition V j := other corr8 j.
Definition D j := order corr8 j.
Definition fixOK j := ClearFactors.test lo8 (value8 j) (other fixed8 j) (order fixed8 j) 1.
Definition patchOK m t j :=
  let r:=red lo8 (mulp (linear t) (part8 j)) in
  ClearFactors.test lo8 (part8 j) (V j) (D j) m &&
  equal (times m (exact_scale m r)) r &&
  Z.eqb (val (V j) t mod m) 0.

Lemma fixed_rows : each 11 fixOK=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nine : each 9 (fun i=>patchOK 9 (Z.of_nat i) i)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma five : each 5 (fun i=>patchOK 5 (Z.of_nat i) (9+i)%nat)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma seven : each 7 (fun i=>patchOK 7 (Z.of_nat i) (14+i)%nat)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma big : (0<length lo8)%nat.
Proof. cbn;lia. Qed.

Definition prepared n m j :=
  0<=D j /\ (forall z,rel (val octic z) (val (part8 j) z*val (V j) z) (m*2^D j)) /\
  clears lo8 m (mulp (linear n) (part8 j)) /\
  clears lo8 m (mulp (fall octic n) (V j)).

Lemma prepare n m j (p:0<m) (hm:(m|val octic n)) (c:patchOK m (n mod m) j=true) :
    prepared n m j.
Proof.
  unfold patchOK in c. cbv zeta in c. rewrite !Bool.andb_true_iff,Z.eqb_eq in c.
  destruct c as [[k e] t].
  assert (step:(m|n-n mod m)).
  { exists (n/m). pose proof (Z.div_mod n m ltac:(lia));nia. }
  split.
  - apply Bool.andb_true_iff in k. apply Z.leb_le;tauto.
  - split;[apply (result _ _ _ _ _ big k)|].
    split.
    + exact (clear_u _ _ _ _ _ big (same_list _ _ e) step).
    + apply (clear_v lo8 (n mod m));[apply Z.mod_divide;[lia|exact t]|exact step|exact hm].
Qed.

Definition a n := choose n 9.
Definition b n := (9+choose n 5)%nat.
Definition c n := (14+choose n 7)%nat.

Lemma entries n e (h:val octic n=315*2^e) :
  prepared n 9 (a n) /\ prepared n 5 (b n) /\ prepared n 7 (c n).
Proof.
  destruct (chosen n 9 ltac:(lia)) as [l9 [_ e9]].
  destruct (chosen n 5 ltac:(lia)) as [l5 [_ e5]].
  destruct (chosen n 7 ltac:(lia)) as [l7 [_ e7]].
  split;[|split].
  - apply prepare;[lia|rewrite h;exists (35*2^e);ring|].
    rewrite e9. exact (use_each 9 _ nine _ l9).
  - apply prepare;[lia|rewrite h;exists (63*2^e);ring|].
    rewrite e5. exact (use_each 5 _ five _ l5).
  - apply prepare;[lia|rewrite h;exists (45*2^e);ring|].
    rewrite e7. exact (use_each 7 _ seven _ l7).
Qed.
