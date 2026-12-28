import Original
namespace EveryPair
open Repair Fusion
open Triangle (everyRel Bit Local Fits Odd)
def allN (p : Nat → Prop) := ∀ n,p n
def allB (p : Bool → Prop) := ∀ b,p b
def allF (p : Bits → Prop) := ∀ w,p w
def allS (p : Stock → Prop) := ∀ s,p s
def allR (p : Report → Prop) := ∀ r,p r
def allD (p : (Nat → Nat) → Prop) := ∀ d,p d
def eqB (x y : Bool) := x=y
def adjust := Repair.change
def rev (x : Bool) := !x
def original (n : Nat) (s : Stock) (j : Nat) (x : Bool) :=
  ∃ w, Walk n true s w ∧ w j=x ∧ w (j+1)=x
def forced (n : Nat) (s : Stock) (j : Nat) (u : Bool) :=
  ∀ w, Walk n true s w → ∀ i≤n, w i=jump j u i

def FusionLaw : Prop :=
everyCode (fun nextName => everyN (fun a =>
  everyN (fun e => everyN (fun x => everyN (fun f => everyN (fun y => everyN (fun c =>
    everyN (fun d => everyN (fun z =>
      iffP (Fuse nextName a e x (Pack f y) y c d z)
           (both (Chain nextName a e x f y c) (SameB e x d z)))))))))))
def ObstructionLaw : Prop :=
everyRel Bit (fun p => everyRel Bit (fun q => everyRel Bit (fun r =>
  iffP (both (Local Bit p q r) (denied (Fits Bit p q r))) (Odd p q r))))
def TriangleLaw : Prop :=
allR (fun p => allR (fun q => allR (fun r =>
  iffP (failure p q r) (priced p q r))))
def OfferLaw : Prop :=
allN (fun a => allB (fun x => allN (fun b => allB (fun y =>
  iffP (stitches a x b y) (both (eqN a b) (eqB x y))))))
def ClosedLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allD (fun d => allF (fun w => allF (fun z =>
  iffP (checked n g s d w z) (joined n g s d w z)))))))
def WitnessLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  iffP (witnessed n g s) (Supports n g s))))
def TransformLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allF (fun w =>
  iffP (Draw n g s w) (Walk n (prefixBit g n) (labels g s) (adjust g w))))))
def SupportLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  iffP (Supports n g s) (full n (prefixBit g n) (labels g s)))))
def StartLaw : Prop :=
allN (fun n => allS (fun s =>
  iffP (seated n s) (oneOrMore n s)))
def OldLaw : Prop :=
allN (fun n => allS (fun s => allN (fun i => allB (fun x =>
  implies (ltN i n)
  (iffP (original n s i x) (covers n s i x))))))
def OnlyLaw : Prop :=
allN (fun n => allS (fun s => allN (fun j => allB (fun u =>
  implies (singleOnly n s j u)
  (both (seated n s)
    (both (forced n s j u)
    (denied (full n true s))))))))
def TwoLaw : Prop :=
allN (fun n => allS (fun s =>
  iffP (full n true s) (bothWays n s)))
def ShapeLaw : Prop :=
allN (fun n => allS (fun s =>
  implies (ltN 0 n)
  (iffP (full n true s) (either (trio n s) (box n s)))))
def RawLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  implies (ltN 0 n)
  (implies (eqB (prefixBit g n) true)
  (iffP (witnessed n g s) (either (trio n (labels g s)) (box n (labels g s))))))))
def TransferLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allN (fun k =>
  implies (eqB (prefixBit g n) true)
  (iffP (repairable n g s k) (normalized n (labels g s) k))))))
def PriceLaw : Prop :=
allN (fun n => allF (fun g =>
  implies (ltN 0 n)
  (implies (eqB (prefixBit g n) true)
  (allS (fun s => allN (fun k =>
  iffP (repairable n g s k) (either (both (trio n (labels g s)) (leN 3 k)) (both (box n (labels g s)) (leN 4 k)))))))))
def ThreeLaw : Prop :=
allN (fun n => allF (fun g => allN (fun k =>
  implies (leN 3 n)
  (implies (eqB (prefixBit g n) true)
  (iffP (repairable n g allOpen k) (leN 3 k))))))
def PairLaw : Prop :=
allN (fun n => allS (fun s =>
  iffP (full n false s) (partner n s)))
def EvenLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s =>
  implies (eqB (prefixBit g n) false)
  (iffP (witnessed n g s) (partner n (labels g s))))))
def ZeroLaw : Prop :=
allN (fun n => allF (fun g => allS (fun s => allN (fun k =>
  implies (eqB (prefixBit g n) false)
  (repairable n g s k)))))

theorem fusion_law : FusionLaw := by
  exact Fusion.fusion_law
theorem obstruction_law : ObstructionLaw := by
  exact Triangle.obstruction_law
theorem triangle_law : TriangleLaw := by
  exact Repair.triangle_price
theorem offer_law : OfferLaw := by
  exact Repair.link
theorem closed_law : ClosedLaw := by
  exact Repair.chain_iff
theorem witness_law : WitnessLaw := by
  exact Repair.witness_iff
theorem transform_law : TransformLaw := by
  exact Repair.switch
theorem support_law : SupportLaw := by
  exact Repair.recode
theorem start_law : StartLaw := by
  exact Repair.start_iff
theorem old_law : OldLaw := by
  intro _ _ _ _; exact Repair.old_iff
theorem only_law : OnlyLaw := by
  exact Repair.rigid
theorem two_law : TwoLaw := by
  exact Repair.full_iff
theorem shape_law : ShapeLaw := by
  intro _ _; exact Repair.complete_iff
theorem raw_law : RawLaw := by
  exact Repair.obstruction
theorem transfer_law : TransferLaw := by
  intro _ _ _ _; exact Repair.carried
theorem price_law : PriceLaw := by
  intro _ _; exact Repair.price
theorem three_law : ThreeLaw := by
  exact Repair.three
theorem pair_law : PairLaw := by
  exact Repair.even_iff
theorem even_law : EvenLaw := by
  exact Repair.preserved
theorem zero_law : ZeroLaw := by
  exact Repair.no_cost
end EveryPair
