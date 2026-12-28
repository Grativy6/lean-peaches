From Stdlib Require Import Arith ZArith List Bool Lia PeanoNat.
Require Import PolynomialRows Pinch Track PascalJet Cell Gate Inspect Pressure.
Require Tickets512 RowScale CertifiedRows.
Open Scope Z_scope.

Definition cap512 := Tickets512.ceiling512.
Definition address := 0x101883f1bfbf0bd5f710452da27945f519d9344fc6ed8c1e3e0beff94ae98725.
Definition modulus := 2*cap512.
Definition closeAt s t := shuts 487 s modulus t.
Definition follows x := exists t,0<=t /\ x=1+bits 487*t /\ (bits 253|t-address).

Fixpoint commonZ (k:nat) := match k with
 | O=>1 | S j=>Z.lcm (commonZ j) (Z.of_nat k) end.
Lemma commonZ_cast k : (commonZ k|Z.of_nat (RowScale.common k)).
Proof.
 induction k as [|j ih];[apply Z.divide_1_l|].
 change (Z.lcm (commonZ j) (Z.of_nat (S j))|Z.of_nat (Nat.lcm (RowScale.common j) (S j))).
 apply Z.lcm_least.
 - eapply Z.divide_trans;[exact ih|]. apply cast_div,Nat.divide_lcm_l.
 - apply cast_div,Nat.divide_lcm_r.
Qed.
Lemma identify q B : ThreeCells.upper q B=true ->
  commonZ (2*q-1)=Z.of_nat q*B ->
  Z.of_nat q*B=Z.of_nat (RowScale.common (2*q-1)).
Proof.
 unfold ThreeCells.upper. rewrite andb_true_iff. intros [h _] eq.
 destruct (CertifiedRows.multiple_ok _ _ h) as [p all].
 apply Z.divide_antisym_nonneg;[lia|lia|rewrite <-eq;apply commonZ_cast|].
 assert (m:Nat.divide (RowScale.common (2*q-1)) (Z.to_nat (Z.of_nat q*B))).
 { apply RowScale.least. intros i b. apply CertifiedRows.uncast.
   rewrite Z2Nat.id by lia. exact (all _ b). }
 apply cast_div in m. rewrite Z2Nat.id in m by lia. exact m.
Qed.
Lemma computed : commonZ (2*512-1)=Z.of_nat 512*cap512.
Proof. vm_compute;reflexivity. Qed.
Lemma cap_exact : 512*cap512=Z.of_nat (RowScale.common 1023).
Proof. exact (identify 512 cap512 Tickets512.ceiling_ok512 computed). Qed.

Lemma last_low : ~closeAt 252 address.
Proof. unfold closeAt,shuts,load. vm_compute;discriminate. Qed.
Lemma stop_now : closeAt 253 address.
Proof. unfold closeAt,shuts. apply Z.ltb_lt. vm_compute;reflexivity. Qed.
Lemma stop_price t : (bits 253 | t-address) -> forall s,closeAt s t <-> (253<=s)%nat.
Proof.
 intro h. apply first_stop;[lia| |].
 - intro p. apply last_low. apply (proj1 (inherited _ _ _ _ _ (drop 252 253 _ ltac:(lia) h)) p).
 - apply (proj2 (inherited _ _ _ _ _ h)). exact stop_now.
Qed.

Definition first P :=
  match value P with
  | _::b::xs=>top_check 280 26 253 b xs &&
       (low 253 (den P+high 26 (4*b)*address)=?0)
  | _=>false
  end.
Definition third P :=
  match value P with
  | a::b::xs=>stop 32 1023 26 a b xs
  | _=>false
  end.

Lemma one_ok : first (warm 280 512 1 1023)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma three_ok : third (warm 32 512 3 1023)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma impossible P n z : valid 32 512 3 1023 P -> third P=true ->
  Z.of_nat (S n)=512*(3+4*z) -> (bits 764|Sums n 1023) -> False.
Proof.
 intros [D [f [g [_ [_ [tr u]]]]]] test eq hit.
 unfold third in test. destruct (value P) as [|a [|b xs]];try discriminate.
 unfold stop in test. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,Z.eqb_eq in test.
 apply (constant _ _ _ _ _ 26 tr ltac:(lia) ltac:(tauto) ltac:(tauto) ltac:(tauto) z).
 rewrite (proj2 (u _ _ eq)). apply Z.divide_mul_r. exact (drop 26 764 _ ltac:(lia) hit).
Qed.

Lemma first_read P n z : valid 280 512 1 1023 P -> first P=true -> 0<=z ->
    Z.of_nat (S n)=512*(1+4*z) -> (bits 764|Sums n 1023) -> follows (1+4*z).
Proof.
 intros [D [f [g [agreement [_ [tr u]]]]]] test zp eq hit.
 unfold first in test. destruct (value P) as [|a [|b xs]];try discriminate.
 rewrite andb_true_iff,Z.eqb_eq in test. destruct test as [v q].
 destruct (top_ok _ _ _ _ _ _ _ tr v) as [_ [_ [l [tg h]]]].
 assert (origin:g 0=bits (26+485)*D).
 { destruct (u 511%nat 0 eq_refl) as [_ start]. rewrite start,saturated by lia. apply Z.mul_comm. }
 assert (test0:(bits 253|D+l*address)).
 { apply zero_test in q.
   pose proof (plus 253 _ _ _ _ (Track.lower 280 253 _ _ ltac:(lia) agreement) (weight _ _ _ address h)) as add.
   unfold agrees in add.
   replace (D+l*address) with (D+address*l-(den P+address*high 26 (4*b))+
                                   (den P+high 26 (4*b)*address)) by ring.
   apply Z.divide_add_r;assumption. }
 assert (val:(bits (26+485+253)|g (4*z))) by
    (rewrite (proj2 (u _ _ eq));apply Z.divide_mul_r;exact hit).
 destruct (lift_digit _ _ _ _ _ _ _ _ tg origin val ltac:(lia) test0) as [t [a0 b0]].
 exists t. split;[pose proof (positive 485);nia|]. split;[|assumption].
 replace (bits 487) with (4*bits 485) by reflexivity. rewrite a0. ring.
Qed.

Lemma receive n x : x mod 2=1 -> Z.of_nat (S n)=512*x ->
    (bits 764|Sums n 1023) -> follows x.
Proof.
 intros odd eq hit. pose proof (Z.div_mod x 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound x 4 ltac:(lia)). pose proof (Z.div_mod x 2 ltac:(lia)).
 assert (x mod 4=1 \/ x mod 4=3) as [a|a] by lia.
 - assert (xp:0<=x/4) by (apply Z.div_pos;lia).
   replace x with (1+4*(x/4)) in eq |- * by lia. exact (first_read _ _ _ (warm_ok _ _ _ _) one_ok xp eq hit).
 - exfalso. exact (impossible _ n (x/4) (warm_ok _ _ _ _) three_ok ltac:(lia) hit).
Qed.
Lemma rejects x : follows x -> ~(x|modulus).
Proof.
 intros [t [p [eq h]]]. rewrite eq. apply (test 487 253 modulus t address ltac:(lia) h p).
 - vm_compute;reflexivity.
 - exact stop_now.
Qed.
