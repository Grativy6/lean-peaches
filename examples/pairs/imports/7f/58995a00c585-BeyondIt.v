(* The only word data consumed are four observed maxima, their
   example positions, and two bits or less at the low ends. *)
From Stdlib Require Import Arith PeanoNat ZArith List Lia.
Require Import SignedFits PolynomialRows FirstPass KeepFactorial WhichSide.
Require ShortPrice RowScale OddArithmetic.
Open Scope nat_scope.

Definition hit := RowScale.hit.
Definition warning n k :=
  Nat.log2_up (RowScale.ways n k + if k <? n then 1 else 0)=S (Nat.log2_up (RowScale.ways n k)).

(* Reuse the width test in Room A's SevenLamps, with the same Pascal sum. *)
Lemma width_edge m (pos:0<m) :
    Nat.log2_up (S m)=S (Nat.log2_up m) <-> exists b,m=2^b.
Proof.
  split.
  - intro extra. exists (Nat.log2_up m).
    destruct (Nat.eq_dec m 1) as [same|ne];[subst;reflexivity|].
    pose proof (Nat.log2_up_spec m ltac:(lia)).
    assert (hi:~S m<=2^Nat.log2_up m).
    { intro h. apply (proj1 (Nat.log2_up_le_pow2 (S m) _ ltac:(lia))) in h. lia. }
    lia.
  - intros [b eq]. subst. rewrite Nat.log2_up_succ_pow2,Nat.log2_up_pow2;lia.
Qed.

Theorem power_rule n k : warning n k <-> hit n k.
Proof.
  unfold warning,hit,RowScale.hit,OddArithmetic.power.
  pose proof (RowScale.larger n 0 k (Nat.le_0_l _)) as lo.
  change (1<=RowScale.ways n k) in lo.
  destruct (Nat.ltb_spec k n).
  - rewrite Nat.add_1_r,width_edge by lia. tauto.
  - rewrite Nat.add_0_r. split;[lia|intros [h _];lia].
Qed.

Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.

Definition input18 := report (word 18 0 (digits 9)) 30 48946543 0 /\
                       report (word 18 1 (digits 9)) 26 183432127 0.
Definition input20 := report (word 20 0 (digits 10)) 32 147848581 1 /\
                       report (word 20 1 (digits 10)) 27 60971821 1.

Definition safe (m:nat) c e q u :=
  forall s j,0<=s -> 0<=j<2 -> j+2*s+q < 2*z m*u -> s+e<digits m+c.

Lemma cost18 u : safe 9 11 0 52 u <-> u<=33554443.
Proof.
  unfold safe. change (digits 9) with 301989952. change (z 9) with 9.
  split;[intro paid|intros;lia].
  destruct (Z_le_gt_dec u 33554443);[assumption|].
  specialize (paid 301989963 0 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma cost20 u : safe 10 27 1 61 u <-> u<=33554444.
Proof.
  unfold safe. change (digits 10) with 335544384. change (z 10) with 10.
  split;[intro paid|intros;lia].
  destruct (Z_le_gt_dec u 33554444);[assumption|].
  specialize (paid 335544410 0 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma bound_charge n k b q (fit:(k<=n)%nat) (price:(bits q<fact k))
    (power:RowScale.ways n k=(2^b)%nat) (live:(0<n)%nat) :
    z b+z q<z k*(Z.log2 (z n)+1).
Proof.
  pose proof (KeepFactorial.count k n fit) as cap. rewrite power in cap.
  apply Nat2Z.inj_le in cap. rewrite Nat2Z.inj_mul,!Nat2Z.inj_pow,Nat2Z.inj_add in cap.
  assert (bridge:forall j, z (ShortPrice.fac j)=fact j).
  { induction j;[reflexivity|cbn [ShortPrice.fac fact];rewrite Nat2Z.inj_mul,IHj;reflexivity]. }
  rewrite bridge in cap. change (z 1) with 1 in cap. change (z 2) with 2 in cap.
  pose proof (Z.log2_spec (z n) ltac:(lia)) as [_ upper]. unfold Z.succ in upper.
  pose proof (proj1 (Z.mul_lt_mono_pos_r (2^z b) _ _
               (Z.pow_pos_nonneg 2 (z b) ltac:(lia) ltac:(lia))) price) as h.
  pose proof (Z.log2_nonneg (z n)).
  assert (top:2^(z b+z q)<2^(z k*(Z.log2 (z n)+1))).
  { rewrite Z.pow_add_r,(Z.mul_comm (z k)),Z.pow_mul_r by lia.
    unfold bits in h. rewrite Z.mul_comm.
    eapply Z.lt_le_trans;[exact h|].
    eapply Z.le_trans;[exact cap|apply Z.pow_le_mono_l;lia]. }
  apply (proj2 (Z.pow_lt_mono_r_iff 2 _ (z k*(Z.log2 (z n)+1)) ltac:(lia) ltac:(nia)));exact top.
Qed.

Lemma classified n m c e q u
    (setup:forall j,0<=j<2 -> exists h a,h<64+z c /\ report (word (2*m) j (digits m)) h a e)
    (weight:(bits q<fact (2*m))) (valid:0<=e)
    (enough:safe m (z c) e (z q) u)
    (room:forall b, hit n (2*m) -> n<>(2*(2*m)+1)%nat -> z (RowScale.ways n (2*m))=2^b ->
                  (bits (64+c)|word (2*m) b 64+1))
    (low:Z.log2 (z n)<u) : warning n (2*m) <-> n=(2*(2*m)+1)%nat.
Proof.
  rewrite power_rule. split;[intro paid|intros ->;apply RowScale.halfway].
  destruct (Nat.eq_dec n (2*(2*m)+1)) as [eq|off];[assumption|exfalso].
  destruct (proj2 paid) as [b power]. unfold OddArithmetic.power in power.
  pose proof (proj1 paid) as live.
  pose proof (bound_charge _ _ _ _ (Nat.lt_le_incl _ _ live) weight power ltac:(lia)) as charge.
  assert (eq:z (RowScale.ways n (2*m))=2^z b) by (rewrite power,Nat2Z.inj_pow;reflexivity).
  pose proof (room _ paid off eq) as after.
  unfold bits in after. rewrite Nat2Z.inj_add in after. change (z 64) with 64 in after.
  rewrite Nat2Z.inj_mul in charge. change (z 2) with 2 in charge.
  pose proof (Z.div_mod (z b) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (z b) 2 ltac:(lia)).
  set (s:=z b/2) in *. set (j:=z b mod 2) in *.
  assert (pj:0<=j<2) by lia. assert (ps:0<=s) by lia.
  replace (z b) with (j+2*s) in after by lia.
  rewrite parity in after by lia.
  destruct (setup j pj) as [h [a [paid0 data]]].
  assert (cheap:j+2*s+z q<2*z m*u) by nia.
  specialize (enough s j ps pj cheap).
  assert (nonneg:0<=digits m) by (unfold digits;lia).
  pose proof (outside (2*m) j (s+64) (digits m) (64+z c) h a e ltac:(repeat split;lia) data paid0 after).
  lia.
Qed.

Theorem min18_0 (data:input18) d (p:0<=d) :
    everywhere 9 0 11 d <-> 20<=d.
Proof.
  pose proof (proj1 data) as yes.
  rewrite (sharp 9 0 30 48946543 0 11 d ltac:(lia) p yes
    ltac:(unfold digits;change (z 9) with 9;lia));lia.
Qed.

Theorem min18_1 (data:input18) d (p:0<=d) :
    everywhere 9 1 11 d <-> 16<=d.
Proof.
  pose proof (proj2 data) as yes.
  rewrite (sharp 9 1 26 183432127 0 11 d ltac:(lia) p yes
    ltac:(unfold digits;change (z 9) with 9;lia));lia.
Qed.

Theorem min20_0 (data:input20) d (p:0<=d) :
    everywhere 10 0 27 d <-> 6<=d.
Proof.
  pose proof (proj1 data) as yes.
  rewrite (sharp 10 0 32 147848581 1 27 d ltac:(lia) p yes
    ltac:(unfold digits;change (z 10) with 10;lia));lia.
Qed.

Theorem min20_1 (data:input20) d (p:0<=d) :
    everywhere 10 1 27 d <-> 1<=d.
Proof.
  pose proof (proj2 data) as yes.
  rewrite (sharp 10 1 27 60971821 1 27 d ltac:(lia) p yes
    ltac:(unfold digits;change (z 10) with 10;lia));lia.
Qed.

Theorem later_hit18 (data:input18) n (low:Z.log2 (z n)<33554443) :
    warning n 18 <-> n=37%nat.
Proof.
  refine (classified n 9 11 0 52 33554443 _ _ ltac:(lia) _ _ low).
  - intros j small. assert (j=0 \/ j=1) by lia. destruct H as [-> | ->].
    + exists 30,48946543. split;[lia|exact (proj1 data)].
    + exists 26,183432127. split;[lia|exact (proj2 data)].
  - vm_compute;reflexivity.
  - exact ((proj2 (cost18 33554443)) (Z.le_refl _)).
  - intros b paid off pow.
    exact (deep 18 n b 11 (bits 200) _ _ _ (positive 200)
      (FirstPass.later18 n paid off) pow save18).
Qed.

Theorem later_hit20 (data:input20) n (low:Z.log2 (z n)<33554444) :
    warning n 20 <-> n=41%nat.
Proof.
  refine (classified n 10 27 1 61 33554444 _ _ ltac:(lia) _ _ low).
  - intros j small. assert (j=0 \/ j=1) by lia. destruct H as [-> | ->].
    + exists 32,147848581. split;[lia|exact (proj1 data)].
    + exists 27,60971821. split;[lia|exact (proj2 data)].
  - vm_compute;reflexivity.
  - exact ((proj2 (cost20 33554444)) (Z.le_refl _)).
  - intros b paid off pow.
    exact (deep 20 n b 27 (bits 216) _ _ _ (positive 216)
      (FirstPass.later20 n paid off) pow save20).
Qed.

Lemma original (a:input18) (b:input20) n k (which:k=18%nat \/ k=20%nat)
    (low:Z.log2 (z n)<33554432) : warning n k <-> n=(2*k+1)%nat.
Proof.
  destruct which as [-> | ->].
  - exact (later_hit18 a n ltac:(lia)).
  - exact (later_hit20 b n ltac:(lia)).
Qed.

Lemma old_place (data:input20) : test 10 0 0 187695771 32.
Proof.
  unfold test;split;[lia|split;[vm_compute;discriminate|]].
  change (run (word 20 0 (digits 10)) 147848581 32).
  exact (proj1 (proj2 (proj2 (proj1 data)))).
Qed.

Lemma moved_place (data:input20) : test 10 0 27 187695798 5.
Proof.
  unfold test;split;[lia|split;[vm_compute;discriminate|]].
  change (run (word 20 0 (digits 10)) 147848581 32).
  exact (proj1 (proj2 (proj2 (proj1 data)))).
Qed.

Lemma before (data:input20) : ~test 10 0 27 187695771 0.
Proof.
  intros [_ [_ prior]].
  change (run (word 20 0 (digits 10)) (147848581+32) 27) in prior.
  destruct (proj1 data) as [_ [_ [left [no _]]]].
  pose proof (combine _ 147848581 32 27 ltac:(lia) ltac:(lia) ltac:(lia) left prior) as bad.
  apply (no 147848581 ltac:(lia)).
  exact (shorter _ _ (32+27) (32+1) ltac:(lia) bad).
Qed.

Lemma after (data:input20) : ~test 10 0 27 187695798 6.
Proof. exact ((proj2 (min20_0 data 6 ltac:(lia))) ltac:(lia) 187695798 ltac:(lia)). Qed.

Definition unique32 :=
  forall i,0<=i -> run (word 20 0 (digits 10)) i 32 -> i=147848581.

Theorem at_five (data:input20) (one:unique32) s : test 10 0 27 s 5 <-> s=187695798.
Proof.
  split;[intros [a [b hit]]|intros ->;exact (moved_place data)].
  specialize (one (digits 10-(s+5)) ltac:(lia) hit).
  change (digits 10) with 335544384 in one;lia.
Qed.

(* A necessary reading follows directly from the predecessor and the
   inherited digits, without any bound on run length in the measured word. *)
Theorem forced m j c s d (nonneg:0<=j /\ 0<=c) (left:c<=s)
    (limit:0<=d<=64) (fits:s+d<=digits m)
    (low:(2^(64+c)|word (2*m) j (s+64)+1)) : test m j c s d.
Proof.
  split;[exact left|split;[exact fits|]].
  pose proof (shift _ (64-d) (64+c) ltac:(lia) low) as keep.
  pose proof (drop (2*m) j (s+d) (64-d) ltac:(lia) ltac:(lia)) as down.
  replace (s+d+(64-d)) with (s+64) in down by lia.
  rewrite down in keep. replace (64+c-(64-d)) with (c+d) in keep by lia.
  unfold run.
  pose proof (drop (2*m) j (s+d) (digits m-(s+d)) ltac:(lia) ltac:(lia)) as up.
  replace (s+d+(digits m-(s+d))) with (digits m) in up by lia.
  rewrite up;exact keep.
Qed.
