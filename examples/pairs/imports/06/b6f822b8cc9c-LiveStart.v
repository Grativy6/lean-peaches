(* The observer starts at row 15+i, with i any natural number.
   This file also proves the converse without supplying the high-case data. *)
From Stdlib Require Import PeanoNat Arith Lia List ZArith Bool.
Require RowScale OddArithmetic EvenWarning ShiftedRow PublicCounter ShortPrice.
Import ListNotations.
Open Scope nat_scope.
Definition warning := EvenWarning.warning.
Definition bell i t := warning (15+i+t) 14.
Definition single := forall n, warning n 14 <-> n=29.
Definition copy i j := forall t, bell i t <-> bell j t.
Definition phase i := i mod 16.
Definition pulse i t := (phase (i+t) <? 2).
Definition actual i t := (RowScale.ways (15+i+t) 14 mod 2 =? 1).

Lemma period16 m : (m+16) mod 16=m mod 16.
Proof. replace (m+16) with (m+1*16) by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.

Lemma reduce_count n : RowScale.ways n 14 mod 2 = RowScale.ways (phase n) 14 mod 2.
Proof.
  induction n as [n ih] using lt_wf_ind.
  destruct (Nat.lt_ge_cases n 16).
  - unfold phase;rewrite (Nat.mod_small n 16) by lia;reflexivity.
  - set (m:=n-16).
    destruct (ShiftedRow.period_row 14 m 1 ltac:(lia)) as [q eq].
    rewrite !ShiftedRow.read_row in eq.
    change (Z.of_nat (RowScale.ways (m+16) 14)-Z.of_nat (RowScale.ways m 14)=q*2)%Z in eq.
    replace n with (m+16) by (unfold m;lia).
    unfold phase. rewrite period16. fold (phase m). rewrite <- (ih m ltac:(unfold m;lia)).
    apply Nat2Z.inj;rewrite !Nat2Z.inj_mod.
    replace (Z.of_nat (RowScale.ways (m+16) 14)) with
      (Z.of_nat (RowScale.ways m 14)+q*Z.of_nat 2)%Z by lia.
    now rewrite Z.mod_add by lia.
Qed.

Lemma finite {A:Type} (xs:list A) (p:A->bool) :
    forallb p xs=true -> forall x, In x xs -> p x=true.
Proof. now rewrite forallb_forall. Qed.
Lemma check16 (p:nat->bool) :
    forallb p (seq 0 16)=true -> forall i, i<16 -> p i=true.
Proof. intros test i h. apply (finite _ _ test);apply in_seq;lia. Qed.

Lemma parity i t : actual i t=pulse i t.
Proof.
  assert (table:forall j, j<16 -> Bool.eqb
     (RowScale.ways (phase (15+j)) 14 mod 2 =? 1) (j <? 2)=true)
    by (apply (check16 (fun j => Bool.eqb
     (RowScale.ways (phase (15+j)) 14 mod 2 =? 1) (j <? 2)));vm_compute;reflexivity).
  unfold actual,pulse. rewrite reduce_count,<-Nat.add_assoc.
  replace (phase (15+(i+t))) with (phase (15+phase (i+t)))
    by (unfold phase;rewrite Nat.Div0.add_mod_idemp_r;reflexivity).
  apply Bool.eqb_true_iff,table. unfold phase;apply Nat.mod_upper_bound;lia.
Qed.

Lemma line i j (same:phase i=phase j) t : pulse i t=pulse j t.
Proof.
  unfold pulse,phase in *. rewrite (Nat.Div0.add_mod i),(Nat.Div0.add_mod j). now rewrite same.
Qed.
Lemma later i t : pulse (i+16) t=pulse i t.
Proof. apply line;unfold phase;apply period16. Qed.
Lemma shift t i : pulse i t=pulse i (phase t).
Proof. unfold pulse,phase;now rewrite Nat.Div0.add_mod_idemp_r. Qed.

Lemma again x b s :
    (PublicCounter.unit b |
      Z.of_nat (RowScale.ways (x+s*ShiftedRow.span_at 14 b) 14)-
      Z.of_nat (RowScale.ways x 14))%Z.
Proof.
  induction s as [|s ih].
  - rewrite Nat.mul_0_l,Nat.add_0_r,Z.sub_diag;apply Z.divide_0_r.
  - rewrite Nat.mul_succ_l,Nat.add_assoc.
    pose proof (ShiftedRow.period_row 14 (x+s*ShiftedRow.span_at 14 b) b ltac:(lia)) as one.
    rewrite !ShiftedRow.read_row in one.
    destruct ih as [a H], one as [c K]. exists (a+c)%Z;nia.
Qed.

Lemma incompatible n m b c (lt:n<m) (hn:RowScale.ways n 14=OddArithmetic.power b)
    (hm:RowScale.ways m 14=OddArithmetic.power c)
    (eq:(PublicCounter.unit (S b)|
     Z.of_nat (RowScale.ways m 14)-Z.of_nat (RowScale.ways n 14))%Z) : False.
Proof.
  pose proof (ShortPrice.grows (S n) m 14 lt) as more.
  rewrite RowScale.legal in more.
  pose proof (RowScale.larger n 0 13 ltac:(lia)) as pos.
  change (1<=RowScale.ways n 13) in pos.
  assert (ltb:b<c).
  { destruct (Nat.lt_ge_cases b c);[assumption|]. pose proof (OddArithmetic.mono c b ltac:(lia));lia. }
  rewrite hn,hm in eq. destruct eq as [a ha].
  change (Z.of_nat (OddArithmetic.power c)-Z.of_nat (OddArithmetic.power b)=
    a*Z.of_nat (OddArithmetic.power (S b)))%Z in ha.
  replace c with (S b+(c-S b)) in ha by lia.
  rewrite OddArithmetic.pp,OddArithmetic.du,!Nat2Z.inj_mul in ha.
  pose proof (OddArithmetic.p_pos b).
  assert ((0<Z.of_nat (OddArithmetic.power b))%Z) by lia.
  destruct (Z.le_gt_cases (Z.of_nat (OddArithmetic.power (c-S b))) a);nia.
Qed.

Theorem leave i j n (lt:i<j) (start:15+i<=n) (paid:warning n 14) : ~copy i j.
Proof.
  intro agree. set (s:=j-i).
  assert (iterate:forall a,warning (n+s*a) 14).
  { induction a as [|a ih].
    - now rewrite Nat.mul_0_r,Nat.add_0_r.
    - specialize (agree (n+s*a-(15+i))). unfold bell in agree.
      replace (15+i+(n+s*a-(15+i))) with (n+s*a) in agree by lia.
      replace (n+s*S a) with (15+j+(n+s*a-(15+i))) by (unfold s;nia).
      now apply agree. }
  apply EvenWarning.power_rule in paid. destruct paid as [_ [b val]].
  set (P:=ShiftedRow.span_at 14 (S b)).
  specialize (iterate P). apply EvenWarning.power_rule in iterate.
  destruct iterate as [_ [c eq]].
  assert (0<P) by apply PublicCounter.power.
  apply (incompatible n (n+s*P) b c ltac:(unfold s;nia) val eq). exact (again n (S b) s).
Qed.

Lemma middle : warning 29 14.
Proof. apply EvenWarning.power_rule, (RowScale.halfway 14). Qed.

Lemma thirty k (positive:0<k) : ~RowScale.hit (S (S (2*k))) k.
Proof.
  intros [_ [b val]].
  pose proof (RowScale.complement (S (2*k)) k k ltac:(lia)) as eq.
  rewrite OddArithmetic.du in eq.
  pose proof (ShortPrice.grows (S (2*k)) (S (S (2*k))) k ltac:(lia)) as ge.
  pose proof (ShortPrice.above (S (S (2*k))) (S k) ltac:(lia)) as pos.
  pose proof (RowScale.complement (S (S (2*k))) k (S k) ltac:(lia)) as more.
  rewrite OddArithmetic.du in more. change (RowScale.ways (S (S (2*k))) k+(RowScale.ways (S (S (2*k))) k+RowScale.F.bin (S (S (2*k))) (S k))=2*OddArithmetic.power (S (2*k))) in more.
  destruct k as [|k].
  - (* Only positive allowances use strict growth. *)
    lia.
  - rewrite RowScale.legal in val. pose proof (RowScale.larger (S (2*S k)) 0 k ltac:(lia)) as h.
    change (1<=RowScale.ways (S (2*S k)) k) in h.
    destruct (Nat.le_gt_cases b (2*S k)) as [lo|up].
    + pose proof (OddArithmetic.mono b _ lo);lia.
    + pose proof (OddArithmetic.mono _ b up). rewrite RowScale.legal in ge,more. lia.
Qed.

Lemma two_bits (x y z:bool) : x=y \/ x=z \/ y=z.
Proof. destruct x,y,z;tauto. Qed.

Definition complete (note:nat->bool) :=
  forall i j, note i=note j -> phase i=phase j -> copy i j.

Theorem unique note (view:complete note) : single.
Proof.
  intro n. split;[|intros ->;exact middle].
  intro yes. destruct (Nat.eq_dec n 29);[assumption|].
  assert (31<=n).
  { pose proof (proj1 (EvenWarning.power_rule n 14) yes) as hit.
    pose proof (proj1 (ShortPrice.half_count _ _ hit)).
    destruct (Nat.eq_dec n 30);[subst;exfalso;exact (thirty 14 ltac:(lia) hit)|lia]. }
  exfalso. destruct (two_bits (note 0) (note 16) (note 32)) as [e|[e|e]].
  - exact (leave 0 16 n ltac:(lia) ltac:(lia) yes (view _ _ e eq_refl)).
  - exact (leave 0 32 n ltac:(lia) ltac:(lia) yes (view _ _ e eq_refl)).
  - exact (leave 16 32 n ltac:(lia) ltac:(lia) yes (view _ _ e eq_refl)).
Qed.
