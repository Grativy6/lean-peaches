From Stdlib Require Import Arith Lia List Bool.
Require KnownEnds FourSites.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition nextN (a : nat) := S a.
Definition Menu := KnownEnds.menu.
Definition put (r w:nat) (l:Menu) := (r,w)::l.
Definition nilBook : Menu := nil.
Definition bookSize (l:Menu) := length l.
Definition allLists (P:list nat -> Prop) := forall xs,P xs.
Definition uniqueRows (xs:list nat) := NoDup xs.
Definition inList := @In nat.
Definition lengthN := @length nat.
Definition pow2 n := 2^n.
Definition low k e := k mod 2^e.
Definition badge := KnownEnds.badge.
Definition total := KnownEnds.number.
Definition prediction := KnownEnds.predicts.
Definition small := KnownEnds.small.
Definition lit (b:bool) := b=true.
Definition reaches := FourSites.reaches.

Definition Keys : Menu :=
put 14 7 (
put 27 10 (
put 29 12 (
put 46 7 (
put 78 13 (
put 91 7 (
put 110 8 (
put 123 7 (
put 155 8 (
put 187 9 (
put 206 9 (
put 238 8 (
put 283 9 (
put 315 9 (
put 334 9 (
put 443 11 (
put 462 11 (
put 539 10 (
put 571 11 (
put 974 11 (
put 1012 12 (
put 1053 14 (
put 1102 11 (
put 1467 11 (
put 1486 14 (
put 1595 11 (
put 1614 11 (
put 1998 13 (
put 2036 14 nilBook))))))))))))))))))))))))))))
.

Definition Missing : nat -> Prop :=
fun k => allN (fun q => allLists (fun xs => implies (uniqueRows xs)
  (implies (allN (fun r => implies (inList r xs) (reaches k q r)))
    (leN (plusN (lengthN xs) 2) k))))
.

Definition CensusLaw : Prop :=
both (eqN (lengthN small) 127) (both (uniqueRows small)
  (allN (fun r => implies (inList r small)
    (allN (fun k => implies (eqN (low k 14) r) (Missing k))))))
.

Definition SpreadLaw : Prop :=
allN (fun k => implies (lit (badge Keys k)) (Missing k))
.

Definition EarlyLaw : Prop :=
allN (fun i => implies (leN i 2048) (eqB (badge Keys i) (prediction i)))
.

Definition CountLaw : Prop :=
both (eqN (bookSize Keys) 29) (eqN (total Keys 14) 975)
.

Definition PeriodLaw : Prop :=
allN (fun k => eqB (badge Keys k) (badge Keys (low k 14)))
.

Definition FlipLaw : Prop :=
allN (fun j => implies (ltN j 14)
  (someN (fun x => both (ltN (plusN x (pow2 j)) (pow2 14))
    (both (ltN (low x (nextN j)) (pow2 j))
       (negP (eqB (badge Keys x) (badge Keys (plusN x (pow2 j)))))))))
.

Theorem census_law : CensusLaw.
Proof. exact KnownEnds.status. Qed.
Theorem spread_law : SpreadLaw.
Proof. exact KnownEnds.common. Qed.
Theorem early_law : EarlyLaw.
Proof. exact KnownEnds.early_match. Qed.
Theorem count_law : CountLaw.
Proof. exact (conj eq_refl KnownEnds.total_codes). Qed.
Theorem period_law : PeriodLaw.
Proof. exact KnownEnds.repeat14. Qed.
Theorem flip_law : FlipLaw.
Proof.
  intros j J. unfold ltN in J.
  destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]];try lia;
    [exists 14|exists 12|exists 10|exists 6|exists 11|exists 27|exists 29|exists 29|exists 29|exists 29|exists 590|exists 29|exists 78|exists 1053].
  all: unfold both,ltN,negP,eqB;split;[apply Nat.ltb_lt;vm_compute;reflexivity|
      split;[apply Nat.ltb_lt;vm_compute;reflexivity|vm_compute;discriminate]].
Qed.
