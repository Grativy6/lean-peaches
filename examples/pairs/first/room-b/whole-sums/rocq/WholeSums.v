From Stdlib Require Import List PeanoNat Arith Lia Bool.
Require Import GoodPositions WholeBlocks EveryWindow FourSwitches.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition plusN (a b : nat) := a+b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition calibrated := cover.
Definition sparseInput := cover.
Definition everyPattern := density.
Definition margin := thin.
Definition priceFits f b m w c := exists fail, length fail<=c /\ accepts f b m w fail.
Definition freeBits f b m w c :=
  exists keys,NoDup keys /\ incl keys (seq 0 w) /\ w<=length keys+c /\ good f b m keys.
Definition sharp w c :=
  exists fail:list nat,length fail=c /\ (forall i,In i fail->i<2^w) /\
    forall keys,NoDup keys->incl keys (seq 0 w)->
     (forall xs,NoDup xs->incl xs keys->~In (value xs) fail)-> length keys+c<=w.
Definition streak f b m w L := exists i,m<=i /\ i+L<=m+w /\ block f b i L.
Definition after f b m L := exists i,m<=i /\ block f b i L.
Definition together f b := exists T,thick T /\ unrestricted f b T.
Definition bounded (g:Reading) := forall n,g n<=n.
Definition missing (g:Reading) (n:nat) := n-g n.
Definition measured t v := estimate (16+2*t)=Some v.
Definition same := actual.

Definition OriginalLaw : Prop :=
allMap (fun f => implies (calibrated f) (everyPattern f))
.

Definition UniformLaw : Prop :=
allMap (fun f => implies (sparseInput f) (allN (fun b => allN (fun q => margin f b q))))
.

Definition FreeLaw : Prop :=
allMap (fun f => allN (fun b => allN (fun m => allN (fun w => allN (fun c =>
  implies (priceFits f b m w c) (freeBits f b m w c))))))
.

Definition SharpLaw : Prop :=
allN (fun w => allN (fun c => implies (leN c w) (sharp w c)))
.

Definition RunLaw : Prop :=
allMap (fun f => allN (fun b => allN (fun m => allN (fun w => allN (fun c =>
  allN (fun k => implies (priceFits f b m w c)
  (implies (leN (timesN (nextN c) k) w) (streak f b m w k))))))))
.

Definition LongerLaw : Prop :=
allMap (fun f => implies (sparseInput f)
  (allN (fun b => allN (fun m => allN (fun k => after f b m k)))))
.

Definition InfiniteLaw : Prop :=
allMap (fun f => implies (sparseInput f) (allN (fun b => together f b)))
.

Definition RootsLaw : Prop :=
allMap (fun g => implies (bounded g) (allN (fun b => allN (fun u =>
 iffP (eqN (missing g (plusN b u)) (missing g b))
      (eqN (g (plusN b u)) (plusN (g b) u))))))
.

Definition CountLaw : Prop :=
allN (fun t => implies (ltN t 16)
 (both (implies (ltN t 15) (measured t 0)) (implies (eqN t 15) (measured t 2))))
.

Definition SwitchLaw : Prop :=
allN (fun t => implies (ltN t 16) (iffP (same t) (neN t 15)))
.

Theorem original_law : OriginalLaw.
Proof. exact EveryWindow.original. Qed.

Theorem uniform_law : UniformLaw.
Proof. exact EveryWindow.uniform. Qed.

Theorem free_law : FreeLaw.
Proof.
  intros f b m w c [fail [p z]].
  destruct (GoodPositions.simultaneous _ _ _ _ _ z) as [xs [nd [small [size ok]]]].
  exists xs. split;[exact nd|split;[exact small|split;[lia|assumption]]].
Qed.

Theorem sharp_law : SharpLaw.
Proof. intros w c h. exact (GoodPositions.optimal c w h). Qed.

Theorem run_law : RunLaw.
Proof.
  intros f b m w c k [fail [p z]] fit.
  unfold leN,timesN,nextN in fit.
  exists (tile m k fail). apply GoodPositions.stretch;[exact z|nia].
Qed.

Theorem longer_law : LongerLaw.
Proof.
  intros f h b m k. destruct (WholeBlocks.fresh _ h) as [g ok].
  exists (g b m k);apply ok.
Qed.

Theorem infinite_law : InfiniteLaw.
Proof. exact WholeBlocks.infinite_choices. Qed.

Theorem roots_law : RootsLaw.
Proof.
  intros g h b u. unfold iffP,eqN,plusN,missing.
  pose proof (h b). pose proof (h (b+u)). lia.
Qed.

Theorem count_law : CountLaw.
Proof.
  intros t m. pose proof (FourSwitches.counts t m) as h.
  unfold both,implies,ltN,eqN,measured. destruct (Nat.eqb_spec t 15);split;intro given;auto;lia.
Qed.

Theorem switch_law : SwitchLaw.
Proof. exact FourSwitches.four. Qed.
