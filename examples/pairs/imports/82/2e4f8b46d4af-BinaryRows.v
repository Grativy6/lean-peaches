(* Room A. Construct the full period catalogue in signed binary
   arithmetic. A surviving prefix has just two possible extensions. *)
From Stdlib Require Import List ZArith PeanoNat Arith Lia.
Require Import PublicCounter ShiftedRow.
Require RowScale ShortPrice OddArithmetic CertifiedRows PolynomialRows SevenLamps CheckPascal SplitRows.
Import ListNotations.
Open Scope nat_scope.

Definition count := RowScale.ways.
Definition amount := SevenLamps.amount.
Definition size n k := Nat.log2_up (count n k).
Definition prec k x := Z.to_nat (Z.log2_up (amount k x)).
Definition period k b := PolynomialRows.bits (Nat.log2 k+b).
(* k! contributes w forced zeros. Keep only d+w places in the joint
   falling-product and binomial-sum recurrence from Room B's #008. *)
Definition passes k d x :=
  let w:=SplitRows.depth (PolynomialRows.fact k) in
  let mask:=Z.ones (Z.of_nat (d+w)) in
  if Nat.eqb d 0 then true else (snd (CheckPascal.sweep mask x k)=?0)%Z.
Definition raw k n b := (unit b | row n (S k))%Z.
Definition needed k u n := Nat.divide (pow (size u k)) (count n k).

Lemma cast_pow b : PolynomialRows.bits b=Z.of_nat (pow b).
Proof. unfold PolynomialRows.bits,pow. rewrite Nat2Z.inj_pow. reflexivity. Qed.
Lemma period_nat k b : period k b=Z.of_nat (span_at k b).
Proof. apply cast_pow. Qed.
Lemma positive_count n k : 0<count n k.
Proof. exact (RowScale.larger n 0 k (Nat.le_0_l _)). Qed.
Lemma exact_amount k n : amount k (Z.of_nat n)=Z.of_nat (count n k).
Proof. apply SevenLamps.read_count. Qed.
Lemma exact_prec k n : prec k (Z.of_nat n)=size n k.
Proof.
  unfold prec,size. rewrite exact_amount.
  pose proof (positive_count n k) as P. set (t:=count n k).
  assert (B: forall i, (Z.log2_up (Z.of_nat t)<=Z.of_nat i)%Z <-> Nat.log2_up t<=i).
  { intro i. rewrite <- Z.log2_up_le_pow2 by lia.
    rewrite <- Nat.log2_up_le_pow2 by lia. rewrite Nat2Z.inj_le, Nat2Z.inj_pow. reflexivity. }
  pose proof (B (Nat.log2_up t)). pose proof (B (Z.to_nat (Z.log2_up (Z.of_nat t)))). lia.
Qed.
Lemma fact_pos k : (0<PolynomialRows.fact k)%Z.
Proof. induction k;cbn [PolynomialRows.fact];[lia|apply Z.mul_pos_pos;lia]. Qed.

Lemma masked k x d (P:0<d) :
  snd (CheckPascal.sweep (Z.ones (Z.of_nat d)) x k)=
    (PolynomialRows.poly k x mod PolynomialRows.bits d)%Z.
Proof.
  destruct (proj2 (PolynomialRows.sweep_ok d x k)) as [q E].
  apply Z.mod_unique with (q:=q).
  - left. destruct k as [|k].
    + destruct d;[lia|]. rewrite SplitRows.twice.
      change (0<=1<2*PolynomialRows.bits d)%Z.
      pose proof (PolynomialRows.positive d);lia.
    + cbn [CheckPascal.sweep].
      destruct (CheckPascal.sweep (Z.ones (Z.of_nat d)) x k) as [a b].
      cbn [snd]. rewrite Z.land_ones by lia. apply Z.mod_pos_bound,PolynomialRows.positive.
  - nia.
Qed.

Lemma passes_nat k b n : passes k b (Z.of_nat n)=true <-> raw k n b.
Proof.
  unfold passes,raw,unit. rewrite read_row,<-cast_pow.
  destruct (Nat.eqb_spec b 0) as [->|L].
  - split;[intros;apply Z.divide_1_l|intros;reflexivity].
  - rewrite Z.eqb_eq,masked,Z.mod_divide,PolynomialRows.poly_eq
      by (first [apply PolynomialRows.nonzero|lia]).
    pose proof (fact_pos k) as H. split.
    + apply SplitRows.strip;lia.
    + intros [q Q]. destruct (SplitRows.extract (PolynomialRows.fact k) ltac:(lia)) as [r R].
      exists (q*(2*r+1))%Z. rewrite PolynomialRows.concat,Q. rewrite R at 1. ring.
Qed.
Lemma raw_nat k n b : raw k n b <-> Nat.divide (pow b) (count n k).
Proof.
  unfold raw,unit,count. rewrite read_row. split;[apply CertifiedRows.uncast|apply PolynomialRows.cast_div].
Qed.
Lemma drop k n b : raw k n (S b) -> raw k n b.
Proof.
  unfold raw. rewrite unit_step. intros [q Q]. exists (2*q)%Z. nia.
Qed.

Definition grid k x := map (fun t => (x+Z.of_nat t)%Z) (seq 0 (pow (Nat.log2 k))).
Definition extend k b (xs:list Z) :=
  xs ++ map (fun y=>(y+period k b)%Z) xs.
Fixpoint tree k x b :=
  match b with
  | O=>grid k x
  | S j=>filter (passes k (S j)) (extend k j (tree k x j))
  end.

Lemma grid_spec k u x : In x (grid k (Z.of_nat u)) <->
  exists n:nat, x=Z.of_nat n /\ u<=n<u+span_at k 0.
Proof.
  unfold grid,span_at. rewrite Nat.add_0_r,in_map_iff. split.
  - intros (j&E&I). apply in_seq in I. exists (u+j). lia.
  - intros (n&E&L). exists (n-u). rewrite in_seq. lia.
Qed.

Theorem tree_spec k u b (P:0<k) : forall x,
  In x (tree k (Z.of_nat u) b) <->
  exists n:nat, x=Z.of_nat n /\ u<=n<u+span_at k b /\ raw k n b.
Proof.
  induction b as [|b ih];intro x;cbn [tree].
  - rewrite grid_spec. split.
    + intros (n&E&A). exists n. split;[exact E|split;[exact A|apply Z.divide_1_l]].
    + intros (n&E&A&_). now exists n.
  - assert (D:span_at k (S b)=span_at k b+span_at k b) by apply more.
    rewrite D,filter_In. unfold extend. rewrite in_app_iff,in_map_iff,ih.
    split.
    + intros [[(n&->&A&_)|(y&E&Y)] H].
      * exists n. split;[reflexivity|]. split;[lia|now apply passes_nat].
      * apply ih in Y as (n&->&A&_). rewrite period_nat,<-Nat2Z.inj_add in E.
        subst x. exists (n+span_at k b). split;[reflexivity|]. split;[lia|now apply passes_nat].
    + intros (n&->&A&R). split;[|now apply passes_nat].
      apply drop in R. destruct (lt_dec n (u+span_at k b)).
      * left. exists n. split;[reflexivity|]. split;[lia|exact R].
      * right. exists (Z.of_nat (n-span_at k b)). rewrite period_nat,ih.
        split;[lia|]. exists (n-span_at k b). split;[reflexivity|]. split;[lia|].
        apply (proj1 (coarser k _ _ P)).
        replace (n-span_at k b+span_at k b) with n by lia. exact R.
Qed.

Fixpoint pick (stop:Z) (xs:list Z) : Z :=
  match xs with []=>stop | x::ys=>Z.min x (pick stop ys) end.

Lemma pick_spec h xs :
 (pick h xs=h \/ In (pick h xs) xs) /\
 (pick h xs<=h)%Z /\ forall y, In y xs -> (pick h xs<=y)%Z.
Proof.
  induction xs as [|x xs [E [L M]]];cbn [pick In];[intuition lia|].
  split.
  - destruct (Z_le_dec x (pick h xs)).
    + rewrite Z.min_l by lia. right;now left.
    + rewrite Z.min_r by lia. tauto.
  - split;[lia|intros y [->|Y];[lia|specialize (M y Y);lia]].
Qed.

Definition firstZ k u b := pick (u+period k b)%Z (tree k u b).
Definition first k u b := Z.to_nat (firstZ k (Z.of_nat u) b).

Theorem first_spec k u b (P:0<k) :
 u<=first k u b<u+span_at k b /\
 Nat.divide (pow b) (count (first k u b) k) /\
 forall n,u<=n -> Nat.divide (pow b) (count n k) -> first k u b<=n.
Proof.
  unfold first,firstZ.
  pose proof (tree_spec k u b P) as T.
  destruct (pick_spec (Z.of_nat u+period k b)%Z (tree k (Z.of_nat u) b)) as [E [_ M]].
  assert (I:In (pick (Z.of_nat u+period k b)%Z (tree k (Z.of_nat u) b)) (tree k (Z.of_nat u) b)).
  { destruct E as [E|E];[|exact E].
    destruct (one_period k u b P) as (n&A&R).
    specialize (M (Z.of_nat n) (proj2 (T _) (ex_intro _ n (conj eq_refl (conj A R))))).
    rewrite E,period_nat in M. lia. }
  apply T in I as (v&V&L&Q). rewrite V,Nat2Z.id. split;[exact L|].
  split;[now apply raw_nat|].
  intros n low D. destruct (le_dec v n);[assumption|].
  apply raw_nat in D.
  assert (A:u<=n<u+span_at k b) by lia.
  specialize (M (Z.of_nat n) (proj2 (T _) (ex_intro _ n (conj eq_refl (conj A D))))).
  lia.
Qed.

Definition jumpZ k x := firstZ k x (prec k x).
Definition jump k u := Z.to_nat (jumpZ k (Z.of_nat u)).
Fixpoint walk k u t := match t with O=>u | S j=>jump k (walk k u j) end.

Theorem jump_spec k u (P:0<k) :
 u<=jump k u<u+span_at k (size u k) /\ needed k u (jump k u) /\
 forall n,u<=n -> needed k u n -> jump k u<=n.
Proof.
  unfold jump,jumpZ. rewrite exact_prec. exact (first_spec k u (size u k) P).
Qed.
