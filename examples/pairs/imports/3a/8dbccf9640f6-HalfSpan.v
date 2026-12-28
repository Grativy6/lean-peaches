From Stdlib Require Import Arith PeanoNat Lia.
Require Import OddArithmetic RowScale ShortPrice MiddleRow.
Open Scope nat_scope.

Fixpoint span (n a j:nat) :=
  match j with 0=>0 | S i=>span n a i+F.bin n (a+i) end.
Definition block a d := span (2*a+d) a (S d).

Lemma split n k j : ways n (k+j)=ways n k+span n (S k) j.
Proof.
 induction j as [|j ih].
 - rewrite Nat.add_0_r. cbn [span];lia.
 - rewrite Nat.add_succ_r. change (ways n (k+j)+F.bin n (S (k+j))=ways n k+span n (S k) (S j)).
   rewrite ih. cbn [span]. rewrite Nat.add_succ_l. lia.
Qed.

Lemma identity k d : 2*ways (2*(S k)+d) k+block (S k) d=power (2*S k+d).
Proof.
 unfold block. set (n:=2*S k+d).
 pose proof (complement n k (k+S d) ltac:(unfold n;lia)) as sum.
 rewrite split in sum. lia.
Qed.

Lemma one_side a d t B : 2*t<=d ->
  (forall i,i<=t->Nat.divide (F.bin t i) B) ->
  forall i,i<=t ->
  Nat.divide (F.bin (2*a+d) a) (F.bin (2*a+d) (a+i)*(F.bin (a+t) t*B)) /\
  F.bin (2*a+d) (a+i)*(F.bin (a+t) t*B) <= F.bin (2*a+d) a*(F.bin (a+d) t*B).
Proof.
 intros half divides i le. destruct (divides _ le) as [q eq].
 assert (value:F.bin (2*a+d) (a+i)*(F.bin (a+t) t*B)=
              F.bin (2*a+d) a*(F.bin (a+d) i*F.bin (a+t) (t-i)*q)).
 { rewrite eq. replace (F.bin (2*a+d) (a+i)*(F.bin (a+t) t*(q*F.bin t i)))
     with (F.bin (2*a+d) (a+i)*F.bin (a+t) t*F.bin t i*q) by ring.
   rewrite (exchange a d t i le half). ring. }
 rewrite value. split;[apply Nat.divide_factor_l|].
 apply Nat.mul_le_mono_l. eapply Nat.le_trans;[exact (Nat.mul_le_mono_r _ _ q (comparison _ _ _ _ le half))|].
 rewrite eq. apply Nat.eq_le_incl. ring.
Qed.

Lemma total n a d M C G :
    (forall i,i<=d -> Nat.divide C (F.bin n (a+i)*M) /\ F.bin n (a+i)*M<=C*G) ->
    forall j,j<=S d -> Nat.divide C (span n a j*M) /\ span n a j*M<=j*(C*G).
Proof.
 intros single j. induction j as [|j ih];intro le.
 - change (Nat.divide C 0 /\ 0<=0). split;[apply Nat.divide_0_r|lia].
 - destruct (ih ltac:(lia)). destruct (single j ltac:(lia)).
   cbn [span]. rewrite Nat.mul_add_distr_r. split;[apply Nat.divide_add_r;auto|].
   rewrite Nat.mul_succ_l. lia.
Qed.

Lemma halves a d : exists M T,0<M /\ 0<T /\ block a d*M=F.bin (2*a+d) a*T /\
    T<=power (d+1)*F.bin (a+d) (d/2).
Proof.
 pose proof (Nat.div_mod d 2 ltac:(lia)). pose proof (Nat.mod_upper_bound d 2 ltac:(lia)).
 set (t:=d/2) in *. assert (half:2*t<=d) by lia.
 destruct (common_row t) as [B [pos [dv lim]]].
 pose (M:=F.bin (a+t) t * B).
 pose (C:=F.bin (2*a+d) a). pose (G:=F.bin (a+d) t*B).
 assert (mp:0<M) by (apply Nat.mul_pos_pos;[apply above;lia|auto]).
 assert (cp:0<C) by (apply above;lia).
 assert (term:forall i,i<=d -> Nat.divide C (F.bin (2*a+d) (a+i)*M) /\
                                  F.bin (2*a+d) (a+i)*M<=C*G).
 { intros i l. destruct (le_dec i t) as [b|b].
   - exact (one_side a d t B half dv i b).
   - rewrite <- (reflect (2*a+d) (a+i) ltac:(lia)).
     replace (2*a+d-(a+i)) with (a+(d-i)) by lia. exact (one_side a d t B half dv (d-i) ltac:(lia)). }
 destruct (total _ _ _ _ _ _ term _ (le_n _)) as [[T eq] upper].
 exists M,T. split;[auto|]. unfold block. fold C.
 assert (spos:0<span (2*a+d) a (S d)).
 { cbn [span]. pose proof (above (2*a+d) (a+d) ltac:(lia)). lia. }
 assert (tp:0<T).
 { destruct (Nat.eq_dec T 0);[subst T;rewrite Nat.mul_0_l in eq;pose proof (Nat.mul_pos_pos _ _ spos mp);lia|lia]. }
 split;[auto|]. split;[rewrite eq;ring|].
 assert (cost:S d*B<=power (d+1)).
 { apply Nat.le_trans with (2*((t+1)*B)).
   - rewrite Nat.mul_assoc. apply Nat.mul_le_mono_r;lia.
   - apply Nat.le_trans with (2*power (2*t));[apply Nat.mul_le_mono_l;auto|].
     rewrite <-du. apply mono;lia. }
 apply (proj2 (Nat.mul_le_mono_pos_l _ _ C cp)).
 apply Nat.le_trans with (S d*(C*G)).
 - rewrite Nat.mul_comm,<-eq. exact upper.
 - unfold G. replace (S d*(C*(F.bin (a+d) t*B))) with (C*((S d*B)*F.bin (a+d) t)) by ring.
   apply Nat.mul_le_mono_l. apply Nat.mul_le_mono_r. exact cost.
Qed.
