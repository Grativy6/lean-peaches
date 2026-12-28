From Stdlib Require Import Arith Lia ZArith Bool.
Local Open Scope Z_scope.

Definition reaches (a:nat) (down:bool) (y:Z) :=
  exists u v w z:Z,u+3*v=0 /\
    (u+2*Z.of_nat a*w)+(if down then -1 else 1)*(v+2*Z.of_nat a*z)=y.
Definition image a down (d:nat) := forall y,reaches a down y <-> (Z.of_nat d | y).
Definition same a := forall y,reaches a false y <-> reaches a true y.

Lemma positive a : image a false 2.
Proof.
 intro y. split.
 - intros [u [v [w [z [h <-]]]]]. exists (-v+Z.of_nat a*(w+z)).
   replace u with (-3*v) by lia. change (Z.of_nat 2) with 2. ring.
 - intros [b ->]. exists (3*b),(-b),0,0. change (Z.of_nat 2) with 2. split;ring.
Qed.

Lemma negative a : image a true (if Nat.eqb (a mod 2)%nat 0 then 4%nat else 2%nat).
Proof.
 intro y. pose proof (Nat.div_mod a 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound a 2 ltac:(lia)).
 destruct (Nat.eqb_spec (a mod 2)%nat 0).
 - assert (eGap:Z.of_nat a=2*Z.of_nat (a/2)) by lia. split.
   + intros [u [v [w [z [h <-]]]]].
     exists (-v+Z.of_nat (a/2)*(w-z)). replace u with (-3*v) by lia.
     change (Z.of_nat 4) with 4. rewrite eGap. ring.
   + intros [b ->]. exists (3*b),(-b),0,0. change (Z.of_nat 4) with 4. split;ring.
 - assert (eGap:Z.of_nat a=2*Z.of_nat (a/2)+1) by lia. split.
   + intros [u [v [w [z [h <-]]]]].
     exists (-2*v+Z.of_nat a*(w-z)). replace u with (-3*v) by lia.
     change (Z.of_nat 2) with 2. ring.
   + intros [b ->]. exists (-3*Z.of_nat (a/2)*b),(Z.of_nat (a/2)*b),b,0.
     change (Z.of_nat 2) with 2. rewrite eGap. split;ring.
Qed.
Lemma agree a : same a <-> (a mod 2=1)%nat.
Proof.
 pose proof (Nat.mod_upper_bound a 2 ltac:(lia)). split.
 - intro eq. specialize (eq 2). rewrite (positive a 2),(negative a 2) in eq.
   destruct (Nat.eqb_spec (a mod 2)%nat 0); [|lia].
   assert (d:(2|2)) by (exists 1;reflexivity).
   destruct (proj1 eq d) as [b h]. change (2=b*4) in h. lia.
 - intros h y. rewrite (positive a y),(negative a y),h. tauto.
Qed.
