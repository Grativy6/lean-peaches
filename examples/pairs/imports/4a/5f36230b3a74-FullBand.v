From Stdlib Require Import PeanoNat Arith Lia Bool.
Require Import OddArithmetic RowScale ShortPrice Movable SmallBand SmallTest.
Open Scope nat_scope.

Definition widthHit n k :=
  Nat.log2_up (ways n k + (if k<?n then 1 else 0)) = S (Nat.log2_up (ways n k)).
Lemma warning n k : widthHit n k <-> hit n k.
Proof.
 unfold widthHit,hit. destruct (Nat.ltb_spec0 k n) as [le|le].
 - pose proof (larger n 0 k ltac:(lia)) as positive.
   change (1<=ways n k) in positive.
   split.
   + intro step. split; [auto|]. exists (Nat.log2_up (ways n k)).
     unfold power.
     pose proof (proj2 (Nat.log2_up_le_pow2 (ways n k) (Nat.log2_up (ways n k))
       ltac:(lia)) (le_n _)).
     pose proof (proj2 (Nat.log2_up_lt_pow2 (ways n k+1) (Nat.log2_up (ways n k))
       ltac:(lia)) ltac:(lia)). lia.
   + intros [_ [b eq]]. unfold power in eq. rewrite eq,Nat.log2_up_pow2 by lia.
     assert (low:b<Nat.log2_up (2^b+1)) by (apply Nat.log2_up_lt_pow2;lia).
     assert (hi:Nat.log2_up (2^b+1)<=S b).
     { apply Nat.log2_up_le_pow2;[lia|]. rewrite Nat.pow_succ_r'. rewrite eq in positive. lia. }
     lia.
 - rewrite Nat.add_0_r. split;[lia|intros [h _];lia].
Qed.

Lemma full k n : 2<=k -> n<=endRow k -> (hit n k <-> n=2*k+1).
Proof.
 intros pos bound. split.
 - intro h. pose proof (proj1 (half_count _ _ h)) as lo.
   destruct (Nat.eq_dec n (2*k+1));[auto|exfalso].
   destruct (le_dec 958 k).
   + exact (large k n l ltac:(lia) bound h).
   + refine (small k n ltac:(lia) _ h). unfold eligible,stop.
     rewrite (proj2 (Nat.eqb_neq k 1) ltac:(lia)).
     unfold endRow,extra in bound. unfold limit. floors k. lia.
 - intros ->. apply halfway.
Qed.
Lemma original k n : 0<k -> n<=3*(k+1) -> (hit n k <-> n=2*k+1).
Proof.
 intros p hi. destruct (le_dec 2 k).
 - apply full;[auto|unfold endRow;lia].
 - assert (k=1) by lia. subst k. split.
   + intro u. pose proof (proj1 (half_count _ _ u)) as lo.
     destruct (Nat.eq_dec n 3);[auto|]. exfalso. refine (small 1 n ltac:(lia) _ u).
     unfold eligible. change (1<=1 /\ 2*1+1<n /\ n<=6). lia.
   + intros ->. apply halfway.
Qed.

Definition safe b := forall k n,2<=k -> n<=3*k+b+extra k ->
    (hit n k <-> n=2*k+1).
Lemma price b : safe b <-> b<=13.
Proof.
 split.
 - intros h. destruct (le_dec b 13);[assumption|].
   pose proof (proj1 (h 3 23 ltac:(lia) ltac:(lia)) first_outlier). lia.
 - intros h k n p high. apply full; [auto|unfold endRow;lia].
Qed.

Lemma band_power k n : 2<=k -> n<=endRow k ->
   ((exists b,ways n k=power b) <-> (n<=k \/ n=2*k+1)).
Proof.
 intros p h. destruct (le_dec n k) as [le|ne].
 - split; [auto|]. intros _. exists n.
   assert (sat:forall j,n<=j -> ways n j=power n).
   { intros j lo. induction lo as [|j u ih];[apply all|].
     change (ways n j+F.bin n (S j)=power n). rewrite F.out,ih by lia. lia. }
   exact (sat k le).
 - pose proof (full _ _ p h) as f. split.
   + intro e. right. apply (proj1 f). split;auto;lia.
   + intros [le|eq];[lia|exact (proj2 (proj2 f eq))].
Qed.

Lemma band k n : 2<=k -> n<=endRow k -> (widthHit n k <-> n=2*k+1).
Proof. intros p h. rewrite warning. exact (full _ _ p h). Qed.

(* The two integral lines meet at k=958. *)
Lemma geometry k n : 2<=k ->
  (n<=endRow k <-> 18*n<=55*k+248 \/ 14*n+20<=43*k).
Proof.
 intro l. unfold endRow,extra. floors k. lia.
Qed.

Lemma best_line c :
   (forall k n,2<=k -> 18*n<=55*k+c -> (widthHit n k <-> n=2*k+1)) <-> c<=248.
Proof.
 split.
 - intro h. destruct (le_dec c 248);[auto|].
   specialize (h 3 23 ltac:(lia) ltac:(lia)). rewrite warning in h.
   pose proof (proj1 h first_outlier). lia.
 - intros h k n p l. apply band;[assumption|]. apply geometry;lia.
Qed.

Lemma later k n : 2<=k -> widthHit n k -> n<>2*k+1 ->
  55*k+248<18*n /\ 43*k<14*n+20.
Proof.
 intros p h ne. destruct (le_dec n (endRow k)).
 - exfalso. apply ne. apply (band _ _ p l). exact h.
 - pose proof (geometry k n p). lia.
Qed.
