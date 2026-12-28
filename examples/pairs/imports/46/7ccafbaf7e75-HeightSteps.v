(* Room A. A row excludes an entire earlier interval at a fixed depth.
   Reuse Room B's interpolation (#008). The allowable precision varies
   by node, since their products of pairwise differences can differ. *)
From Stdlib Require Import List ZArith Arith Lia Sorting.Permutation.
Require Import CheckPascal PolynomialRows SplitRows CertifiedRows.
Require OddArithmetic ShortPrice RowScale.
Import ListNotations.
Open Scope Z_scope.

(* Same divided-difference argument as SplitRows.split_rows, now with
   node-specific widths. An intact list or a residual quadratic works. *)
Theorem by_node two r h (q:Z->nat) k d xs n :
  xs<>[] -> NoDup xs -> k=(length xs+remnant two)%nat ->
  obstruct two r h (leading k) (second k) xs=true ->
  (forall x, In x xs -> (bits d|poly k x)) ->
  (forall x, In x xs -> (h+cost x xs+q x<=S d)%nat) ->
  (forall x, In x xs -> ~(bits (q x)|x-n)) ->
  (bits d|poly k n) -> False.
Proof.
  intros L U E OX W C J A.
  destruct xs as [|y ys];[contradiction|]. cbn [length] in E.
  pose proof (monic k) as G.
  replace k with (S (length ys+remnant two))%nat in G at 1 by lia.
  destruct (proj2 (proj2 G) n) as [g [Y D]]. rewrite Z.mul_1_l in Y.
  apply (obstruction _ _ _ _ _ _ n OX).
  apply (interpolate two h (length ys) (y::ys) eq_refl U _ _ _ Y).
  intros x X. destruct (far _ _ (J x X)) as [Nx Dx].
  apply (strip _ _ _ d Nx).
  - specialize (C x X). lia.
  - rewrite <-D. apply Z.divide_sub_r;auto.
Qed.

Definition check_node h d xs a b x :=
  let q:=(S d-h-cost x xs)%nat in
  (Nat.leb (h+cost x xs) (S d) &&
   (b <=? a+(x-a) mod bits q))%bool.

Definition skip k d h r xs a b :=
  let two:=negb (Nat.eqb k (length xs)) in
  (negb (Nat.eqb (length xs) 0) && distinct xs &&
   Nat.eqb k (length xs+remnant two) &&
   obstruct two r h (leading k) (second k) xs &&
   forallb (check_node h d xs a b) xs &&
   forallb (fun x=>snd (sweep (Z.ones (Z.of_nat d)) x k) =? 0) xs)%bool.

Theorem skipped k d h r xs a b : skip k d h r xs a b=true ->
   forall n, a<=n -> (bits d|poly k n) -> b<=n.
Proof.
  unfold skip. set (two:=negb (Nat.eqb k (length xs))).
  rewrite !Bool.andb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,Nat.eqb_eq,!forallb_forall.
  intros [[[[[P U] V] X] C] T] n A D. destruct (Z_le_gt_dec b n) as [|L];[assumption|exfalso].
  eapply (by_node two r h (fun x=>(S d-h-cost x xs)%nat) k d xs n);
    [|apply distinct_ok;exact U|exact V|exact X| | | |exact D].
  - intros ->;contradiction.
  - intros x I. specialize (T x I). apply Z.eqb_eq in T.
    pose proof (proj2 (sweep_ok d x k)) as G. rewrite T,Z.sub_0_r in G. exact G.
  - intros x I. specialize (C x I). unfold check_node in C.
    rewrite Bool.andb_true_iff,Nat.leb_le in C. lia.
  - intros x I F. specialize (C x I). unfold check_node in C.
    rewrite Bool.andb_true_iff,Z.leb_le in C.
    destruct (residue _ (x-a) (n-a) ltac:(lia) ltac:(replace (x-a-(n-a)) with (x-n) by ring;exact F))
      as (j&J&E).
    pose proof (positive (S d-h-cost x xs)). nia.
Qed.

(* d counts zeros of the ordinary sum. w pays only for k!.
   Neither field needs a primality or a hit assumption. *)
Definition total k n := Z.of_nat (RowScale.ways n k).
Definition zeros k d n := (bits d | total k n).
Definition later k n := (2*k+1<n)%nat.
Definition floor_row k d b :=
  forall n, later k n -> zeros k d n -> b<=Z.of_nat n.
Definition gate k cap d :=
  forall n, later k n -> zeros k d n -> bits cap<=total k n.

Definition jump k w d h r xs b :=
  ((fact k mod bits w =? 0) &&
   skip k (d+w) h r xs (Z.of_nat (2*k+2)) b)%bool.

Theorem jumped k w d h r xs b : jump k w d h r xs b=true -> floor_row k d b.
Proof.
  unfold jump. rewrite Bool.andb_true_iff,Z.eqb_eq,Z.mod_divide by apply nonzero.
  intros [[u U] S] n L [v V]. apply (skipped _ _ _ _ _ _ _ S).
  - unfold later in L;lia.
  - rewrite poly_eq,concat,U. unfold total in V. rewrite V. exists (u*v);ring.
Qed.

Lemma fact_pos k : 0<fact k.
Proof. induction k;cbn [fact];[lia|apply Z.mul_pos_pos;lia]. Qed.

Lemma rise k n b (B:0<=b) (L:b<=Z.of_nat n) :
  poly k b<=fact k*total k n.
Proof.
  pose proof (ShortPrice.grows (Z.to_nat b) n k ltac:(lia)) as G.
  replace b with (Z.of_nat (Z.to_nat b)) at 1 by lia.
  rewrite poly_eq. apply Z.mul_le_mono_nonneg_l;unfold total;[pose proof (fact_pos k)|];lia.
Qed.

Lemma high k d b cap : floor_row k d b ->
  (0<=b /\ fact k*bits cap<=poly k b) -> gate k cap d.
Proof.
  intros F [B C] n L Z. pose proof (rise k n b B (F n L Z)) as G.
  apply (Z.mul_le_mono_pos_l _ _ _ (fact_pos k)). lia.
Qed.

Definition sample k b := poly k b / fact k.
Lemma read k b : 0<=b -> total k (Z.to_nat b)=sample k b.
Proof.
  intro B. unfold sample,total. rewrite <- (Z2Nat.id b B) at 2.
  rewrite poly_eq,Z.mul_comm,Z.div_mul;[reflexivity|pose proof (fact_pos k);lia].
Qed.

Definition cheap k cap d b :=
  ((Z.of_nat (2*k+1) <? b) && (sample k b <? bits cap) &&
   (sample k b mod bits d =? 0))%bool.

Theorem price k d b cap : gate k cap (S d) -> cheap k cap d b=true ->
  forall i, gate k cap i <-> (S d<=i)%nat.
Proof.
  unfold cheap. rewrite !Bool.andb_true_iff,!Z.ltb_lt,Z.eqb_eq,Z.mod_divide by apply nonzero.
  intros H [[L C] Z] i. split.
  - intro G. destruct (le_dec (S d) i) as [|I];[assumption|exfalso].
    assert (B:0<=b) by lia.
    specialize (G (Z.to_nat b) ltac:(unfold later;lia)).
    unfold zeros in G. rewrite (read _ _ B) in G.
    specialize (G (lower i d _ ltac:(lia) Z)). lia.
  - intros I n laterN D. exact (H n laterN (lower _ i _ I D)).
Qed.

Lemma later_depth k n : RowScale.hit n k -> zeros k (2*k) n.
Proof.
  intro H. pose proof (cast_div _ _ (proj2 (ShortPrice.half_count n k H))) as D.
  unfold OddArithmetic.power in D. rewrite Nat2Z.inj_pow in D. exact D.
Qed.
Lemma size_depth k n d : RowScale.hit n k -> bits d<=total k n -> zeros k d n.
Proof.
  intros [_ [j J]]. unfold zeros,total. rewrite J. unfold OddArithmetic.power.
  rewrite Nat2Z.inj_pow. change (bits d<=bits j -> (bits d|bits j)).
  unfold bits at 1 2. intro L. apply raise_bits.
  apply (proj2 (Z.pow_le_mono_r_iff 2 (Z.of_nat d) (Z.of_nat j)
      ltac:(lia) ltac:(lia))) in L. lia.
Qed.
Theorem chain k d e : gate k d (2*k) -> gate k e d ->
  forall n, later k n -> RowScale.hit n k -> bits e<=total k n.
Proof.
  intros G Q n L H. exact (Q n L (size_depth _ _ _ H (G n L (later_depth _ _ H)))).
Qed.
