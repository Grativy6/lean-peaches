From Stdlib Require Import List Arith ZArith Lia.
Require FourSites ReadCensus ReadingPlan Thirteen.
Import ListNotations. Open Scope nat_scope.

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
Definition plusN (a b : nat) := a+b.
Definition asN := Z.to_nat.
Definition allLists (P:list nat->Prop) := forall xs,P xs.
Definition someList (P:list nat->Prop) := exists xs,P xs.
Definition inList := @In nat.
Definition uniqueRows := @NoDup nat.
Definition lengthN := @length nat.
Definition reaches := FourSites.reaches.
Definition losses := ReadCensus.rows.
Definition charge := ReadCensus.delta.
Definition emptyG : list (list nat) := [].
Definition putGroup (r:list nat) (rs:list (list nat)) := r::rs.
Definition oneN (n:nat) := [n].
Definition pairN (n m:nat) := [n;m].
Definition memberG := @In (list nat).
Definition offer := ReadingPlan.names.
Definition modN := Nat.modulo.

Definition Missing : nat -> Prop :=
fun k => allN (fun q => allLists (fun xs => implies (uniqueRows xs)
  (implies (allN (fun r => implies (inList r xs) (reaches k q r)))
    (leN (plusN (lengthN xs) 2) k))))
.

Definition Flag : nat -> Prop :=
fun k => either (both (either (eqN (modN k 32) 14) (eqN (modN k 32) 27))
  (negP (either (eqN k 59) (either (eqN k 590) (either (eqN k 955)
    (either (eqN k 1083) (eqN k 1979)))))))
  (either (eqN k 29) (either (eqN k 1012) (either (eqN k 1053) (eqN k 2036))))
.

Definition Accurate : nat -> nat -> Prop :=
fun k d => someN (fun b => allN (fun q => implies (leN b q)
  (someList (fun xs => both (uniqueRows xs) (both
    (allN (fun r => iffP (reaches k q r) (inList r xs)))
    (eqN (plusN (lengthN xs) d) k))))))
.

Definition AllFull : nat -> Prop :=
fun s => allN (fun i => implies (ltN i 44) (Accurate (plusN s i) 0))
.

Definition Groups : list (list nat) :=
putGroup (oneN 78) (
putGroup (oneN 571) (
putGroup (oneN 974) (
putGroup (oneN 1102) (
putGroup (oneN 1467) (
putGroup (oneN 1998) (
putGroup (oneN 2126) (
putGroup (oneN 4046) (
putGroup (oneN 4174) (
putGroup (pairN 187 206) (
putGroup (pairN 315 334) (
putGroup (pairN 443 462) (
putGroup (pairN 1595 1614) emptyG))))))))))))
.

Definition Share : list nat -> list nat -> Prop :=
fun a b => someN (fun x => both (inList x a) (inList x b))
.

Definition Covers : list nat -> Prop :=
fun xs => allN (fun j => implies (ltN j 47) (Share (offer j) xs))
.

Definition Grouped : list nat -> Prop :=
fun xs => allLists (fun r => implies (memberG r Groups) (Share r xs))
.

Definition CountLaw : Prop :=
both (eqN (lengthN losses) 127) (both (uniqueRows losses)
  (allN (fun k => implies (leN k 2048) (both (either (eqN (charge k) 0) (eqN (charge k) 2))
     (both (iffP (inList k losses) (eqN (charge k) 2)) (Accurate k (charge k)))))))
.

Definition PatternLaw : Prop :=
allN (fun k => implies (leN k 2048) (iffP (inList k losses) (Flag k)))
.

Definition FirstLaw : Prop :=
both (AllFull (asN 6063)) (allN (fun s => implies (AllFull s) (leN (asN 6063) s)))
.

Definition MaximumLaw : Prop :=
allN (fun s => someN (fun i => both (ltN i 45) (Missing (plusN s i))))
.

Definition OptionsLaw : Prop :=
allLists (fun xs => iffP (Covers xs) (Grouped xs))
.

Definition PriceLaw : Prop :=
both (allLists (fun xs => implies (Covers xs) (leN 13 (lengthN xs))))
  (someList (fun xs => both (Covers xs) (eqN (lengthN xs) 13)))
.

Theorem count_law : CountLaw.
Proof.
  split;[exact (proj1 ReadCensus.census)|].
  split;[exact (proj2 ReadCensus.census)|].
  intros k H. exact (conj (ReadCensus.delta_range k)
      (conj (ReadCensus.delta_labels k H) (ReadCensus.count_early k H))).
Qed.
Theorem pattern_law : PatternLaw.
Proof.
  intros k H. unfold iffP,inList,losses;rewrite ReadCensus.delta_labels by exact H.
  unfold ReadCensus.delta, EarlyCounts.losses. unfold Flag,either,both,eqN,modN,negP.
  set (n:=Z.of_nat k). assert (R:(n<=?2048)%Z=true) by (apply Z.leb_le;unfold leN in H;unfold n;lia).
  rewrite R,Bool.andb_true_l.
  match goal with |- Z.to_nat (if ?x then _ else _)=_ <-> _ =>
    assert (A:Z.to_nat (if x then 2 else 0)=2 <-> x=true) by (destruct x;split;congruence || easy);
    rewrite A end.
  cbn [existsb]. rewrite !Bool.orb_true_iff,Bool.andb_true_iff,Bool.negb_true_iff,
    !Bool.orb_false_iff,!Z.eqb_neq,!Z.eqb_eq.
  assert (D:Z.of_nat (k mod 32)=(n mod 32)%Z) by (rewrite Nat2Z.inj_mod;reflexivity).
  unfold n in *;lia.
Qed.
Theorem first_law : FirstLaw.
Proof. exact (conj ReadCensus.filled ReadCensus.least). Qed.
Theorem maximum_law : MaximumLaw.
Proof. exact ReadingPlan.any_start. Qed.
Theorem options_law : OptionsLaw.
Proof. exact Thirteen.equivalent. Qed.
Theorem price_law : PriceLaw.
Proof. split;[exact Thirteen.minimum|exists Thirteen.plan;split;[exact Thirteen.achieves|reflexivity]]. Qed.
