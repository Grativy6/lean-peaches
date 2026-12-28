From Stdlib Require Import Arith ZArith Lia.
Require Import OneMore SixRows.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition nextN (a : nat) := S a.
Definition row (x:Z) := Z.to_nat x.
Definition low := OneMore.passes.
Definition front := OneMore.high.
Definition allTables (test : (nat -> nat -> Prop) -> Prop) := forall f,test f.

Definition R91 : nat :=
row 469474466890223939387744405324262585142035413424758723
.

Definition R92 : nat :=
row 469474466892517312802037171625325127368965683314425877
.

Definition R93 : nat :=
row 469474466892517312802037171625325127368965683314425877
.

Definition R94 : nat :=
row 469474466901194312604572475038386463102698066274680847
.

Definition R95 : nat :=
row 469474466909464713172438681525030864079521726478598154
.

Definition R96 : nat :=
row 469474466917675401959604707900876287099576622532298760
.

Definition possible : nat -> nat -> Prop :=
fun d h => someN (fun n => both (low d n) (front h n))
.

Definition Report : nat -> nat -> nat -> Prop :=
fun d r c => both (low d r) (both (allN (fun n => implies (low d n) (leN r n)))
   (allN (fun h => iffP (possible d h) (leN h c))))
.

Definition Down : (nat -> nat -> Prop) -> Prop :=
fun f => allN (fun d => allN (fun h =>
   both (implies (f (nextN d) h) (f d h)) (implies (f d (nextN h)) (f d h))))
.

Definition Peak : (nat -> nat -> Prop) -> nat -> nat -> Prop :=
fun f d h => both (f d h) (negP (f d (nextN h)))
.

Definition Back : (nat -> nat -> Prop) -> nat -> nat -> Prop :=
fun f d h => both (negP (f d (nextN h))) (f (nextN d) h)
.

Definition ControlLaw : Prop :=
both (possible 91 34)
  (both (negP (possible 92 33))
  (both (possible 93 32)
  (both (negP (possible 94 31))
  (both (negP (possible 95 30)) (possible 96 29)))))
.

Definition NearestLaw : Prop :=
both (Report 91 R91 37)
  (both (Report 92 R92 32)
  (both (Report 93 R93 32)
  (both (Report 94 R94 30)
  (both (Report 95 R95 29) (Report 96 R96 29)))))
.

Definition DownLaw : Prop :=
Down possible
.

Definition PlateauLaw : Prop :=
allTables (fun f => implies (Down f) (allN (fun d => allN (fun h =>
    iffP (Back f d h) (both (Peak f d h) (Peak f (nextN d) h))))))
.

Definition ReturnLaw : Prop :=
allN (fun d => allN (fun h => implies (leN 91 d) (implies (ltN d 96)
  (iffP (Back possible d h)
    (either (both (eqN d 92) (eqN h 32)) (both (eqN d 95) (eqN h 29)))))))
.

Definition BesideLaw : Prop :=
both (eqN R92 R93) (ltN R95 R96)
.

Local Opaque Z.to_nat.
Theorem nearest_law : NearestLaw.
Proof.
  split;[exact (read 91 a91 37 ltac:(lia) ltac:(lia) data91)|].
  split;[exact (read 92 a92 32 ltac:(lia) ltac:(lia) data92)|].
  split;[exact (read 93 a93 32 ltac:(lia) ltac:(lia) data93)|].
  split;[exact (read 94 a94 30 ltac:(lia) ltac:(lia) data94)|].
  split;[exact (read 95 a95 29 ltac:(lia) ltac:(lia) data95)|].
  exact (read 96 a96 29 ltac:(lia) ltac:(lia) data96).
Qed.

Theorem control_law : ControlLaw.
Proof.
  destruct nearest_law as [A [B [C [D [E F]]]]].
  unfold ControlLaw,both,negP.
  split;[apply (proj2 (proj2 A));unfold leN;lia|].
  split;[intro H;apply (proj2 (proj2 B)) in H;unfold leN in H;lia|].
  split;[apply (proj2 (proj2 C));unfold leN;lia|].
  split;[intro H;apply (proj2 (proj2 D)) in H;unfold leN in H;lia|].
  split;[intro H;apply (proj2 (proj2 E)) in H;unfold leN in H;lia|].
  apply (proj2 (proj2 F));unfold leN;lia.
Qed.

Theorem down_law : DownLaw.
Proof.
  intros d h. split;intros [n [L H]];exists n;split;auto.
  - now apply OneMore.takes_low.
  - now apply (OneMore.takes_high h (S h) n ltac:(lia)).
Qed.

Theorem plateau_law : PlateauLaw.
Proof.
  intros f D d h. split.
  - intros [L R]. split;split;auto.
    + exact (proj1 (D d h) R).
    + intro E. exact (L (proj1 (D d (S h)) E)).
  - intros [[_ H] [E _]];split;assumption.
Qed.

Theorem return_law : ReturnLaw.
Proof.
  intros d h A B. unfold leN in A;unfold ltN in B.
  destruct nearest_law as [J [K [L [M [N O]]]]].
  assert (d=91 \/ d=92 \/ d=93 \/ d=94 \/ d=95) by lia.
  unfold iffP,Back,negP,either,both,eqN,nextN.
  destruct H as [->|[->|[->|[->| ->]]]].
  - rewrite (proj2 (proj2 J) (S h)), (proj2 (proj2 K) h);unfold leN;lia.
  - rewrite (proj2 (proj2 K) (S h)), (proj2 (proj2 L) h);unfold leN;lia.
  - rewrite (proj2 (proj2 L) (S h)), (proj2 (proj2 M) h);unfold leN;lia.
  - rewrite (proj2 (proj2 M) (S h)), (proj2 (proj2 N) h);unfold leN;lia.
  - rewrite (proj2 (proj2 N) (S h)), (proj2 (proj2 O) h);unfold leN;lia.
Qed.

Theorem beside_law : BesideLaw.
Proof.
  exact (conj (eq_refl R92) ((proj1 (Z2Nat.inj_lt a95 a96
    (Z.lt_le_incl 0 a95 eq_refl) (Z.lt_le_incl 0 a96 eq_refl))) eq_refl)).
Qed.
