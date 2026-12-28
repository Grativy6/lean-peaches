From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import OddArithmetic RowScale ShortPrice MiddleRow HalfSpan RatioGap.
Open Scope nat_scope.

Lemma step a :
 (2*a+1)*(2*a+2)*ref (S a)=3*(3*a+1)*(3*a+2)*ref a.
Proof.
 assert (top:ref (S a)=3*F.bin (3*a+2) a).
 { apply (proj1 (Nat.mul_cancel_l _ _ (S a) ltac:(lia))). unfold ref.
   replace (3*S a) with (S (3*a+2)) by lia. rewrite F.count. ring. }
 pose proof (vertical (3*a) a ltac:(lia)) as b.
 pose proof (vertical (S (3*a)) a ltac:(lia)) as c.
 replace (S (3*a)-a) with (2*a+1) in b by lia.
 replace (S (S (3*a))-a) with (2*a+2) in c by lia.
 rewrite top. unfold ref. replace (3*a+2) with (S (S (3*a))) by lia.
 replace ((2*a+1)*(2*a+2)*(3*F.bin (S(S(3*a))) a)) with
    (3*(2*a+1)*(F.bin (S(S(3*a))) a*(2*a+2))) by ring.
 rewrite c. replace (3*(2*a+1)*(S (S (3*a))*F.bin (S (3*a)) a)) with
    (3*S (S (3*a))*(F.bin (S (3*a)) a*(2*a+1))) by ring. rewrite b. ring.
Qed.

Fixpoint coefficient (n k : nat) : Z :=
  match k with
  | O => 1%Z
  | S i => let c:=coefficient n i in
    ((Z.of_nat (S n)*c)/Z.of_nat (S i)-c)%Z
  end.

Lemma exact_coeff n k : coefficient n k=Z.of_nat (F.bin n k).
Proof.
 induction k as [|i ih]; [rewrite F.left;reflexivity|].
 cbn [coefficient]. rewrite ih.
 assert (q:(Z.of_nat (F.bin n i)+Z.of_nat (F.bin n (S i)) =
       Z.of_nat (S n)*Z.of_nat (F.bin n i)/Z.of_nat (S i))%Z).
 { apply Z.div_unique_exact; [lia|].
   rewrite <-Nat2Z.inj_add, <-F.next, <- !Nat2Z.inj_mul,F.count. reflexivity. }
 rewrite <-q. ring.
Qed.

Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.
Definition left (a u:nat) := 256*(z a)^2*1024^(z a)*121^(z u).
Definition right (a u:nat) := (z (ref a))^2*27^(z a)*12^(z u).
Definition quiet a u := left a u < right a u.
Definition credit a u i := 19^(z i)*left a u < 16^(z i)*right a u.

Lemma seed : quiet 959 64.
Proof.
 unfold quiet,left,right,ref.
 rewrite <-exact_coeff. apply Z.ltb_lt. vm_compute. reflexivity.
Qed.
Lemma growth a : (959<=a)%nat -> 101*z (ref a) <= 15*z (ref (S a)).
Proof.
 intro h. pose proof (step a) as e. apply (f_equal Z.of_nat) in e.
 rewrite !Nat2Z.inj_mul,!Nat2Z.inj_add,!Nat2Z.inj_mul in e.
 change (z 1) with 1 in e. change (z 2) with 2 in e. change (z 3) with 3 in e.
 assert (b:959<=z a) by lia.
 assert (g:101*((2*z a+1)*(2*z a+2))<=15*(3*(3*z a+1)*(3*z a+2))) by nia.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ ((2*z a+1)*(2*z a+2)) ltac:(nia))).
 apply Z.le_trans with ((15*(3*(3*z a+1)*(3*z a+2)))*z (ref a)).
 - rewrite Z.mul_assoc, (Z.mul_comm ((2*z a+1)*(2*z a+2)) 101).
   apply Z.mul_le_mono_nonneg_r;lia.
 - nia.
Qed.

Lemma price a : 959<=a ->
  19*1024*15^2*(a+1)^2 <= 16*27*101^2*a^2.
Proof. intro h. nia. Qed.
