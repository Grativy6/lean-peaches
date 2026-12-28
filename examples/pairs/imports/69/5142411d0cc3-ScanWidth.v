(* The low digits of the allowance determine every retained term.
   The weight 2^i compensates for the loss of floor(log2 i) bits
   in the binomial coefficient. *)
From Stdlib Require Import Arith Lia ZArith List Ring.
Require Import ThreeCorners PolynomialRows SplitRows FourSums Segment.
Require ShiftedRow PublicCounter RowScale FlatRoster.
Open Scope Z_scope.

Lemma basic i b n : (0<i)%nat ->
  (bits b| Z.of_nat (RowScale.ways (n+2^(Nat.log2 i+b)) i)-Z.of_nat (RowScale.ways n i)).
Proof.
  intro I. pose proof (ShiftedRow.period_row i n b I) as H.
  rewrite !ShiftedRow.read_row in H.
  unfold PublicCounter.unit,PublicCounter.pow in H.
  rewrite Nat2Z.inj_pow in H. exact H.
Qed.

Lemma advance i e n a v : (Nat.log2 i+v<=e)%nat ->
  (bits v|Z.of_nat (RowScale.ways (n+a*2^e) i)-Z.of_nat (RowScale.ways n i)).
Proof.
  intro L. destruct i.
  - change (bits v|1-1). apply Z.divide_0_r.
  - assert (P:Nat.divide (2^(Nat.log2 (S i)+v)) (a*2^e))
      by (apply Nat.divide_mul_r,OddArithmetic.big_dvd;exact L).
    destruct P as [t T];rewrite T. clear T. induction t.
    + rewrite Nat.mul_0_l,Nat.add_0_r,Z.sub_diag. apply Z.divide_0_r.
    + rewrite Nat.mul_succ_l,Nat.add_assoc.
      pose proof (basic (S i) v (n+t*2^(Nat.log2 (S i)+v)) ltac:(lia)) as H.
      set (x:=(n+t*2^(Nat.log2 (S i)+v))%nat) in *.
      set (f:=fun j=>Z.of_nat (RowScale.ways j (S i))) in *.
      change (bits v | f (x+2^(Nat.log2 (S i)+v))%nat-f n).
      replace (f (x+2^(Nat.log2 (S i)+v))%nat-f n) with
         (f (x+2^(Nat.log2 (S i)+v))%nat-f x+(f x-f n)) by ring.
      apply Z.divide_add_r;assumption.
Qed.

Definition ending k b e := exists t:nat,k=(b+t*2^e)%nat.
Lemma binary_cost i k b e :
   (Nat.log2 i<=e)%nat -> ending k b e ->
   (bits (e-Nat.log2 i)| Z.of_nat (FlatRoster.bin k i)-Z.of_nat (FlatRoster.bin b i)).
Proof.
  intros L [t ->]. destruct i.
  - rewrite !FlatRoster.left,Z.sub_diag;apply Z.divide_0_r.
  - pose proof (Nat.log2_le_mono i (S i) ltac:(lia)) as G.
    pose proof (advance (S i) e b t (e-Nat.log2 (S i)) ltac:(lia)) as A.
    pose proof (advance i e b t (e-Nat.log2 (S i)) ltac:(lia)) as B.
    cbn [RowScale.ways] in A. rewrite !Nat2Z.inj_add in A.
    pose proof (Z.divide_sub_r _ _ _ A B) as H.
    unfold RowScale.F.bin in H. unfold FlatRoster.bin.
    destruct H as [y Y]. exists y;lia.
Qed.

Definition fit e a d h i :=
  (Nat.log2 i<=e /\ S h<=i+(d-cost a d i)+(e-Nat.log2 i))%nat.
Lemma constant_entry b k e a d h i : ending k b e -> fit e a d h i ->
  (bits (S h)|entry k a d i-entry b a d i).
Proof.
  intros E [I H]. destruct (binary_cost i k b e I E) as [u U].
  apply (lower _ _ _ H). rewrite !concat.
  unfold entry,weight. exists (phase i*u).
  replace (phase i*bits i*Z.of_nat (FlatRoster.bin k i)*bits (d-cost a d i)-
           phase i*bits i*Z.of_nat (FlatRoster.bin b i)*bits (d-cost a d i)) with
    (phase i*bits i*bits (d-cost a d i)*
        (Z.of_nat (FlatRoster.bin k i)-Z.of_nat (FlatRoster.bin b i))) by ring.
  rewrite U;ring.
Qed.

Lemma complete k b a d h e n : ending k b e ->
  (forall i,(0<i<=n)%nat -> fit e a d h i) ->
  near (S h) (sum k a d n) (sum b a d n).
Proof.
  intros E. induction n; intro A.
  - unfold near. cbn [sum];exists (C 0);ring.
  - specialize (IHn ltac:(intros;apply A;lia)). unfold near in *.
    cbn [sum].
    replace (linear a d (S n)*@sum k a d n +@ C (entry k a d (S n))*@base_part a d n -@
          (linear a d (S n)*@sum b a d n +@ C (entry b a d (S n))*@base_part a d n))
       with (linear a d (S n)*@(sum k a d n-@sum b a d n)+@
           (C (entry k a d (S n))-@C (entry b a d (S n)))*@base_part a d n) by ring.
    apply high_add;[now apply high_left|apply high_right].
    rewrite <-cminus,high_c;apply (constant_entry b k e _ _ _ _ E (A (S n) ltac:(lia))).
Qed.
Lemma keep k a d h n : (h<=n)%nat -> layer h (sum k a d h) -> layer h (sum k a d n).
Proof.
  intros L Y. induction L;[assumption|]. cbn [sum].
  assert (G:layer 0 (linear a d (S m))).
  { exists (linear a d (S m)). split;[apply raw|].
    change (linear a d (S m)=C 1*@linear a d (S m));ring. }
  apply (layer_transport _ _ _ (product _ _ _ _ G IHL)).
  unfold near. rewrite (Radd_comm ringE).
  replace (C (entry k a d (S m))*@base_part a d m+@linear a d (S m)*@sum k a d m-@
    linear a d (S m)*@sum k a d m) with (C (entry k a d (S m))*@base_part a d m) by ring.
  apply high_right;rewrite high_c. unfold entry,weight.
  apply Z.divide_mul_l,Z.divide_mul_l,Z.divide_mul_r,raise_bits;lia.
Qed.
Theorem transfer k b a d h e :
  ending k b e -> (h<=b)%nat ->
  (forall i,(0<i<=h)%nat -> fit e a d h i) ->
  layer h (sum b a d h) -> measured k a d h.
Proof.
  intros E H F A. assert (K:(b<=k)%nat) by (destruct E as [t ->];lia).
  apply keep;[lia|]. exact (layer_transport _ _ _ A (complete _ _ _ _ _ _ _ E F)).
Qed.
