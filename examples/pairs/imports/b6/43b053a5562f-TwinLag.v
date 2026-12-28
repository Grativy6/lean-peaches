(* Room A. The first omitted digit in the difference of two slopes.
   Column zero in the signed grid is a dummy. Column j+1 counts
   subsets of size at most j. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import PublicCounter ShiftedRow.
Open Scope nat_scope.

Definition block m := pow (S m).
Definition stride m a := pow (S m+a).
Definition step (q:nat) (f:vector) : vector :=
    fun n j => (f (n+q)%nat j-f n j)%Z.
Definition adj m a (f:vector) : vector :=
    fun n j => (step (stride m a) f n j
                -f n (j-block m)%nat*unit a-f n (j-pow m)%nat*unit (S a))%Z.
Definition inner m a := adj m a row.
Definition curve m a := step (stride m a) (step (stride m a) row).
Definition cost a := unit (S a).
Definition scale a := (cost a * cost a)%Z.
Definition modbit a := (2*scale a)%Z.

Lemma split_block m : block m=2*pow m.
Proof. reflexivity. Qed.
Lemma large m a n j (L:j<=2*block m) : (cost a|inner m a n j)%Z.
Proof.
  destruct (lift (S m) a n j L) as [z E].
  exists (z-row n (j-pow m)%nat)%Z. unfold cost,inner,adj,step,stride,block.
  unfold error in E. rewrite Z.mul_sub_distr_r. lia.
Qed.
Lemma little m a n j (L:j<=block m) : (2*cost a|inner m a n j)%Z.
Proof.
  rewrite split_block in L. destruct (lift m (S a) n j L) as [z E].
  exists z. unfold cost,inner,adj,step,stride. unfold error in E.
  replace (j-block m) with O by (rewrite split_block;lia).
  rewrite row0,Z.mul_0_l,Z.sub_0_r. rewrite (unit_step (S a)),Nat.add_succ_r in E. exact E.
Qed.

Lemma shift_step j d n :
  row (S n) (S j-d)=(row n (S j-d)%nat + row n (j-d)%nat)%Z.
Proof.
  destruct (le_dec d j).
  - replace (S j-d) with (S (j-d)) by lia. reflexivity.
  - replace (S j-d) with 0 by lia. replace (j-d) with 0 by lia. rewrite !row0. ring.
Qed.
Lemma inner_ok m a : pascal (inner m a).
Proof.
  split.
  - intro n. unfold inner,adj,step. cbn [Nat.sub]. rewrite !row0. ring.
  - intros n j. unfold inner,adj,step.
    replace (S n+stride m a) with (S (n+stride m a)) by lia.
    rewrite !shift_step,!(proj2 init). ring.
Qed.

(* Subtract an all-ones initial row with matching leading entry.
   The remainder starts with a zero, so drop that column. *)
Definition peel (f:vector) : vector :=
   fun n j => (f n (S j)-f O (S O)*row n (S j))%Z.
Lemma peel_ok f (H:pascal f) : pascal (peel f).
Proof.
  destruct H as [F H]. split.
  - intros n. unfold peel. rewrite row1. induction n as [|n I];[ring|].
    change (f (S n) (S O)-f O (S O)*1=0)%Z. rewrite H,F. lia.
  - intros n j. unfold peel. rewrite !H,!(proj2 init). ring.
Qed.
Lemma down f (H:pascal f) n j d :
  peel f n (j-d)=(f n (S j-d)%nat - f O (S O) * row n (S j-d)%nat)%Z.
Proof.
  destruct (le_dec d j).
  - replace (S j-d) with (S (j-d)) by lia. reflexivity.
  - replace (S j-d) with 0 by lia. replace (j-d) with 0 by lia.
    rewrite (proj1 (peel_ok f H)),(proj1 H),row0. ring.
Qed.
Lemma peel_adj m a f (H:pascal f) n j :
  adj m a f n (S j)=(adj m a (peel f) n j + f O (S O)*inner m a n (S j))%Z.
Proof.
  unfold inner,adj,step. rewrite !(down f H). unfold peel. ring.
Qed.

Lemma transfer m a n j D : forall f, pascal f ->
  (forall i,1<=i<=j -> forall v,i+v<=S j -> (D|f O i*inner m a n v)%Z) ->
  (D|adj m a f n j)%Z.
Proof.
  induction j as [|j ih];intros f H T.
  - unfold adj,step. cbn [Nat.sub]. rewrite !(proj1 H). exists 0%Z; ring.
  - rewrite (peel_adj m a f H). apply Z.divide_add_r.
    + apply ih;[now apply peel_ok|]. intros i I v L.
      unfold peel. change (row 0 (S i)) with 1%Z. rewrite Z.mul_1_r,Z.mul_sub_distr_r.
      apply Z.divide_sub_r;apply T;lia.
    + apply T;lia.
Qed.

Theorem square m a n j (L:j<=2*block m) :
  (modbit a|adj m a (inner m a) n j)%Z.
Proof.
  apply transfer;[apply inner_ok|]. intros i I v V. unfold modbit,scale.
  destruct (le_dec i (block m)).
  - destruct (little m a 0 i l) as [x X],(large m a n v ltac:(lia)) as [y Y].
    exists (x*y)%Z. rewrite X,Y. ring.
  - destruct (large m a 0 i ltac:(lia)) as [x X],(little m a n v ltac:(lia)) as [y Y].
    exists (x*y)%Z. rewrite X,Y. ring.
Qed.

Lemma expansion m a n j (L:j<=2*block m) :
  curve m a n j =
    (adj m a (inner m a) n j+
       cost a*inner m a n (j-block m)%nat + 2*cost a*inner m a n (j-pow m)%nat+
       scale a*(row n (j-block m)%nat+row n (j-block m-pow m)%nat))%Z.
Proof.
  unfold curve,inner,adj,step,scale,cost.
  replace (j-block m-block m) with O by lia.
  replace (j-pow m-block m) with (j-block m-pow m) by lia.
  replace (j-pow m-pow m) with (j-block m) by (rewrite split_block;lia).
  rewrite row0,unit_step. ring.
Qed.

Lemma row_parity m n j :
   (2|row n j+row n (j-pow m)%nat-row (n+pow m)%nat j)%Z.
Proof.
  destruct (hops j row 1%Z init ltac:(intros x y _;exists (row x y);ring)
    m n j (Nat.le_refl _)) as [q E]. exists (-q)%Z. lia.
Qed.

Definition marker m k n := row (n+pow m) (S k-block m).
Theorem curve_bit m a n k (L:k<2*block m) :
  (modbit a | curve m a n (S k) - scale a * marker m k n)%Z.
Proof.
  rewrite (expansion m a n (S k) ltac:(lia)).
  destruct (square m a n (S k) ltac:(lia)) as [x X].
  destruct (little m a n (S k-block m) ltac:(lia)) as [y Y].
  destruct (large m a n (S k-pow m) ltac:(lia)) as [z Z].
  destruct (row_parity m n (S k-block m)) as [w W].
  exists (x+y+z+w)%Z. unfold marker. rewrite X,Y,Z.
  replace (row (n+pow m)%nat (S k-block m)%nat) with
    (row n (S k-block m)%nat + row n (S k-block m-pow m)%nat - w*2)%Z by lia.
  unfold modbit,scale. ring.
Qed.

Lemma marker_same m a n k t (L:k<2*block m) :
  (2 | marker m k (n+stride m a*t)%nat-marker m k n)%Z.
Proof.
  unfold marker. induction t as [|t ih].
  - rewrite Nat.mul_0_r,Nat.add_0_r,Z.sub_diag. apply Z.divide_0_r.
  - replace (n+stride m a*S t+pow m) with (n+stride m a*t+pow m+stride m a)
      by (rewrite Nat.mul_succ_r;lia).
    set (x:=n+stride m a*t+pow m).
    destruct (hops (S k) row 1%Z init ltac:(intros i j _;exists (row i j);ring)
      (S m+a) x (S k-block m) ltac:(lia)) as [q Q].
    assert (B:block m<=stride m a).
    { unfold block,stride,pow. apply Nat.pow_le_mono_r;lia. }
    change (row (x+stride m a)%nat (S k-block m)%nat-row x (S k-block m)%nat
       -row x (S k-block m-stride m a)%nat=q*(2*1))%Z in Q.
    replace (S k-block m-stride m a) with 0 in Q by lia. rewrite row0 in Q.
    destruct ih as [c C]. exists (q+c)%Z. unfold x in *. lia.
Qed.
Theorem curve_at m a n k t (L:k<2*block m) :
  (modbit a|curve m a (n+stride m a*t)%nat (S k)-scale a*marker m k n)%Z.
Proof.
  destruct (curve_bit m a (n+stride m a*t) k L) as [x X].
  destruct (marker_same m a n k t L) as [y Y].
  exists (x+y)%Z. unfold modbit in *. nia.
Qed.
