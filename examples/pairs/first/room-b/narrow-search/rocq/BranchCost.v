From Stdlib Require Import Arith PeanoNat List Lia Bool.
Require BranchColor TestStrip RowScale ShortCap StripLedger.
Import ListNotations.
Open Scope nat_scope.
Module C := BranchColor.
Module S := StripLedger.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition allSheets (P:S.sheet->Prop) := forall f,P f.
Definition agrees k d (g:S.sheet) := forall i,In i (S.ledger k d) -> S.sample k i=g i.
Definition knowsLow k d (g:S.sheet) := S.labels k d (S.sample k) g.
Definition keepsFlags k d (g:S.sheet) := forall n,S.uses k d n -> snd (g n)=snd (S.sample k n).
Definition getsKey k d (g:S.sheet) := forall i,In i (C.slim k d) -> C.key k i=g i.
Definition found k d g n := S.read k g d n.
Definition oldCount k d := length (S.ledger k d).
Definition newCount k d := length (C.slim k d).
Definition oldOnce k d := NoDup (S.ledger k d).
Definition newOnce k d := NoDup (C.slim k d).
Definition inside k d := forall n,In n (C.slim k d) -> n<2^S d.
Definition branches k d := length (S.active k d).
Definition variableAt := TestStrip.mixed.
Definition trail := TestStrip.zeros.
Definition color := C.color.
Definition oddK := Nat.Odd.
Definition warns k n := RowScale.hit n k.
Definition final := ShortCap.final.
Definition ceiling d := 2^S d.
Definition power d := 2^d.
Definition cube k := 2*k^3-k+1.
Definition quad k := 2*(k*(2*k-2)+1).

Definition OddLaw : Prop :=
allN (fun k => implies (leN 3 k) (implies (oddK k)
  (both (oldOnce k (final k)) (both (leN (oldCount k (final k)) (cube k))
    (allSheets (fun f => implies (agrees k (final k) f)
      (allN (fun n => iffP (found k (final k) f n) (warns k n)))))))))
.

Definition WidthLaw : Prop :=
allN (fun k => allN (fun d => implies (ltN 0 k) (leN (branches k d) k)))
.

Definition FlagLaw : Prop :=
allN (fun k => allN (fun d => allSheets (fun f => implies (ltN 0 k)
  (implies (knowsLow k d f) (iffP
    (allN (fun n => iffP (found k d f n) (both (ltN n (ceiling d)) (warns k n))))
    (keepsFlags k d f))))))
.

Definition ColorLaw : Prop :=
allN (fun k => allN (fun d => allN (fun r => implies (ltN r (power d))
  (iffP (variableAt k d r) (negP (eqB (color k r) (color k (plusN r (power d)))))))))
.

Definition PriceLaw : Prop :=
allN (fun k => allN (fun d => implies (ltN 0 k)
  (both (newOnce k d) (both (inside k d)
    (eqN (timesN (nextN k) (newCount k d)) (timesN 2 (oldCount k d)))))))
.

Definition ReplayLaw : Prop :=
allN (fun k => allN (fun d => allSheets (fun f => implies (ltN 0 k)
  (implies (getsKey k d f) (allN (fun n => iffP (both (ltN k n) (found 1 d f n))
     (both (ltN n (ceiling d)) (warns k n))))))))
.

Definition QuadraticLaw : Prop :=
allN (fun k => implies (leN 3 k) (implies (oddK k)
  (both (leN (newCount k (final k)) (quad k))
    (allSheets (fun f => implies (getsKey k (final k) f)
      (allN (fun n => iffP (both (ltN k n) (found 1 (final k) f n)) (warns k n))))))))
.

Definition TrapLaw : Prop :=
both (eqN (trail 3 7) (trail 3 15))
  (both (neN (trail 3 7) (trail 3 23)) (negP (eqB (color 3 7) (color 3 15))))
.

Theorem odd_law : OddLaw.
Proof.
  intros k L O. unfold leN in L. assert (K:0<k) by lia.
  split;[apply S.once|]. split.
  - unfold leN,oldCount,cube,final,ShortCap.final.
    eapply Nat.le_trans;[apply S.bill;exact K|].
    assert (E:(k+1)*(k*(2*k-2)+1)+k=2*k^3+1).
    { destruct k;[lia|]. replace (2*S k-2) with (2*k) by lia. replace (S k) with (k+1) by lia. cbn [Nat.pow]. ring. } lia.
  - intros f H n. unfold iffP,found. rewrite (S.read_saved _ _ _ _ K H),S.original by easy.
    split;[intros [_ A];easy|intro T;split;[exact (ShortCap.bounded _ _ L O T)|easy]].
Qed.
Theorem width_law : WidthLaw.
Proof. intros k d K. exact (S.narrow k d K). Qed.
Theorem flag_law : FlagLaw.
Proof. intros k d f K H. exact (S.exact_flags k d f K H). Qed.
Theorem color_law : ColorLaw.
Proof.
  intros k d r L. unfold iffP,variableAt,negP,eqB,color,plusN,power.
  rewrite <-(TestStrip.open_iff _ _ _ L),(C.pair _ _ _ L).
  destruct (C.color k r),(TestStrip.varies k d r);cbn;intuition discriminate.
Qed.
Theorem price_law : PriceLaw.
Proof.
  intros k d K. split;[apply S.once|]. split.
  - exact (C.single k d).
  - unfold eqN,timesN,nextN. rewrite <-Nat.add_1_r. exact (C.balance k d).
Qed.
Theorem replay_law : ReplayLaw.
Proof.
  intros k d f K H n. unfold iffP,both,found.
  rewrite (S.read_saved 1 d (C.key k) f ltac:(lia) H).
  exact (C.relay k d n K).
Qed.
Theorem quadratic_law : QuadraticLaw.
Proof.
  intros k L O. unfold leN in L. assert (K:0<k) by lia.
  split;[exact (C.small k (final k) K)|].
  intros f F n. unfold iffP. pose proof (replay_law k (final k) f K F n) as R.
  unfold iffP in R. rewrite R.
  split;[intros [_ H];easy|intro T;split;[exact (ShortCap.bounded _ _ L O T)|easy]].
Qed.
Theorem trap_law : TrapLaw.
Proof. exact C.trap. Qed.
