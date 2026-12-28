import OneTime
import BlockOrder
namespace Timestamp
open EveryTimestamp Stamp

def allN (p : Nat → Prop) := ∀ n,p n
def allO (n : Nat) (p : Order n → Prop) := ∀ o,p o
def allC (n : Nat) (p : Clock n → Prop) := ∀ o,p o
def allF (p : Link → Prop) := ∀ f,p f
def allH {n : Nat} (a b : Order n) (p : before a b → Prop) := ∀ h,p h
def someF (p : Link → Prop) := ∃ f,p f
def someN (p : Nat → Prop) := ∃ x,p x
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def deny (a : Prop) := ¬a
def iffP (a b : Prop) := a ↔ b
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def addN := Nat.add
def next := Nat.succ
def rank {n : Nat} (a : Order n) := a.r
def times {n : Nat} (a : Clock n) := a.times

def StrictLaw : Prop :=
allN (fun n => allO n (fun t => allN (fun k =>
  iffP (Possible t k) (Fits t k))))
def PointLaw : Prop :=
allN (fun n => allO n (fun t => allN (fun k =>
  iffP (Fits t k) (band t t k))))
def ShiftLaw : Prop :=
allN (fun n => allN (fun k =>
  implies (leN k n)
  (Matching n (shift n k))))
def ScoreLaw : Prop :=
allN (fun n => allO n (fun t => allN (fun k =>
  implies (Fits t k)
  (both (Matching n (shift n k)) (eqN (score t (shift n k)) k)))))
def MixLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allN (fun k =>
  inside a b (mix a b _h k))))))
def ConstructLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allN (fun k => allH a b (fun _h =>
  implies (band a b k)
  (both (inside a b (mix a b _h k))
    (both (Matching n (shift n k))
     (both (eqN (score (mix a b _h k) (shift n k)) k)
      (allN (fun i => implies (ltN i n) (iffP (leN (rank (mix a b _h k) i) (shift n k i)) (ltN i k))))))))))))
def BandLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allN (fun k =>
  iffP (allowed a b k) (band a b k))))))
def EndpointsLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allN (fun k =>
  iffP (allowed a b k)
    (both (someN (fun x => both (Possible b x) (leN x k)))
      (someN (fun y => both (Possible a y) (leN k y)))))))))
def MiddleLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allN (fun x => allN (fun y => allN (fun k => allH a b (fun _h =>
  implies (allowed a b x)
  (implies (allowed a b y)
  (implies (leN x k)
  (implies (leN k y)
  (allowed a b k)))))))))))
def MonotoneLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allF (fun f => allH a b (fun _h =>
  leN (score b f) (score a f))))))
def FixedLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allF (fun f => allN (fun k =>
  iffP (fixed a b f k) (both (leN (score b f) k) (leN k (score a f)))))))))
def StepLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h => allF (fun f => allN (fun i =>
  implies (ltN i n)
  (eqN (score (mix a b _h (next i)) f) (addN (score (mix a b _h i) f) (change a b f i)))))))))
def ToggleLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allN (fun i => allH a b (fun _h =>
  implies (ltN i n)
  (implies (ltN (rank a i) (rank b i))
  (someF (fun f => both (Matching n f)
    (eqN (score (mix a b _h (next i)) f) (addN (score (mix a b _h i) f) 1))))))))))
def RigidLaw : Prop :=
allN (fun n => allO n (fun a => allO n (fun b => allH a b (fun _h =>
  iffP (stable a b) (allN (fun i => implies (ltN i n) (eqN (rank a i) (rank b i))))))))
def RefineLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allO n (fun r =>
  iffP (refines p e r) (inside (endpoint p e 0) (endpoint p e 1) r)))))
def ClockLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  iffP (attainable p e k) (band (endpoint p e 0) (endpoint p e 1) k)))))
def LinkedLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allF (fun f =>
  implies (Matching n f)
  (eqN (score (endpoint p e 0) f) (addN (score (endpoint p e 1) f) (ties p e f)))))))
def ClearLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e =>
  iffP (stable (endpoint p e 0) (endpoint p e 1)) (clear p e))))
def FreeLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (freely n k) (leN k n)))
def BlocksLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (blockwise n k) (either (eqN k n) (eqN k 0))))
def ControlLaw : Prop :=
both (freely 2 1) (deny (blockwise 2 1))
def SubsetLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  implies (atomic p e k)
  (attainable p e k)))))
def PolicyLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  implies (attainable p e k)
  (implies (deny (conflict p e k))
  (Possible (grouped p e (choose p e k)) k))))))
def LostLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e => allN (fun k =>
  iffP (missing p e k) (conflict p e k)))))
def OversizeLaw : Prop :=
allN (fun n => allC n (fun p => allC n (fun e =>
  iffP (someN (fun c => missing p e c)) (large p e))))

theorem strict_law : StrictLaw := by
  intro _ t k;exact EveryTimestamp.possible_iff t k
theorem point_law : PointLaw := by
  intro _ t k;exact pointwise t k
theorem shift_law : ShiftLaw := by
  intro _ _ le;exact shift_matching le
theorem score_law : ScoreLaw := by
  intro _ t _ fit;exact EveryTimestamp.sufficient t fit
theorem mix_law : MixLaw := by
  intro _ _ _ h k;exact between h k
theorem construct_law : ConstructLaw := by
  intro _ _ _ _ h fits;exact build h fits
theorem band_law : BandLaw := by
  intro _ _ _ h k;exact criterion h k
theorem endpoints_law : EndpointsLaw := by
  intro _ _ _ h k;exact endpoints h k
theorem middle_law : MiddleLaw := by
  intro _ _ _ _ _ _ h u v p q;exact interval h u v p q
theorem monotone_law : MonotoneLaw := by
  intro _ _ _ f h;exact monotone h f
theorem fixed_law : FixedLaw := by
  intro _ _ _ h f k;exact rangeFixed h f k
theorem step_law : StepLaw := by
  intro _ _ _ h f _ lt;exact increment h f lt
theorem toggle_law : ToggleLaw := by
  intro _ _ _ _ h lt x;exact toggle h lt x
theorem rigid_law : RigidLaw := by
  intro _ _ _ h;exact rigid h
theorem refine_law : RefineLaw := by
  intro _ p e r;exact bridge p e r
theorem clock_law : ClockLaw := by
  intro _ p e k;exact clockRange p e k
theorem linked_law : LinkedLaw := by
  intro _ p e _ h;exact difference p e h
theorem clear_law : ClearLaw := by
  intro _ p e;exact exactly p e
theorem free_law : FreeLaw := by
  exact bucket
theorem blocks_law : BlocksLaw := by
  exact blocks
theorem control_law : ControlLaw := by
  exact Stamp.test
theorem subset_law : SubsetLaw := by
  intro _ _ _ _ h;exact permits h
theorem policy_law : PolicyLaw := by
  intro _ _ _ _ x y;exact noGap x y
theorem lost_law : LostLaw := by
  intro _ p e k;exact lost p e k
theorem oversize_law : OversizeLaw := by
  intro _ p e;exact Stamp.size p e
end Timestamp
