import OneCurve
open OneCut
noncomputable section

namespace AllAtOnce

def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allSet (f : (Nat → Prop) → Prop) := ∀ s, f s
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def someN (f : Nat → Prop) := ∃ i, f i
def yesB := true
def upwards := OneCut.Rising
def allTable (P : Table → Prop) := ∀ a, P a
def onSamples (P : (Nat → Nat → Nat → Prop) → Prop) := P Stripes.Fixed.AtSample

def Together : Nat → (Nat → Nat → Bool) → Prop :=
fun n a => someN (fun k => allN (fun i => implies (leN i n) (eqB (a k i) yesB)))

def Keeps : Nat → (Nat → Nat → Bool) → Prop :=
fun n a => allN (fun i => implies (leN i n)
  (someN (fun base => allN (fun k => implies (leN base k) (eqB (a k i) yesB)))))

def SharedLaw : Prop :=
allN (fun n => allMap (fun h => allTable (fun a => implies (upwards h)
  (iffP (Forces n h a) (Together n a)))))

def LaterLaw : Prop :=
allN (fun n => allTable (fun a => implies (Keeps n a)
  (someN (fun base => allN (fun k => implies (leN base k)
    (allN (fun i => implies (leN i n) (eqB (a k i) yesB))))))))

def RotationLaw : Prop :=
allN (fun n => allN (fun j => implies (leN j n) (allN (fun start =>
  someN (fun k => both (leN start k) (allN (fun i => implies (leN i n)
    (implies (neN i j) (eqB (omitOne n k i) yesB)))))))))

def FailureLaw : Prop :=
allN (fun n => allMap (fun h => negP (Forces n h (omitOne n))))

def SpacingLaw : Prop :=
allN (fun n => allN (fun s => allSet (fun E => allMap (fun w =>
  implies (onCurve n s E) (implies (spaced n s w)
    (negP (allN (fun i => implies (leN i n) (E (w i))))))))))

def OriginalLaw : Prop :=
onSamples (fun sample => allN (fun b => allN (fun i =>
  implies (leN b 1) (implies (leN 4 i) (someN (fun base => allN (fun m =>
    implies (leN base m) (negP (sample b i m)))))))))

def EscapeLaw : Prop :=
onSamples (fun sample => allN (fun bound => someN (fun base =>
  allN (fun m => implies (leN base m) (allN (fun b => implies (leN b 1)
    (allN (fun i => implies (leN 4 i)
      (implies (sample b i m) (ltN bound i))))))))))

theorem shared_law : SharedLaw := by
  intro n h a rising
  exact ⟨fun forced => OneCut.necessary forced,fun joint => OneCut.common rising joint⟩

theorem later_law : LaterLaw := by
  intro n a keeps
  have each (i : Nat) (hi : i ∈ Finset.range (n+1)) :
      ∃ b : Nat, ∀ k ≥ b, a k i = true := keeps i (Finset.mem_range_succ_iff.mp hi)
  obtain ⟨b,hi⟩ := Stripes.Fixed.finite_max each
  exact ⟨b,fun k late i low => hi k late i (Finset.mem_range_succ_iff.mpr low)⟩

theorem rotation_law : RotationLaw := by
  intro n j low start
  exact OneCut.repeated n j low start

theorem failure_law : FailureLaw := by
  intro n h test
  exact OneCut.quorum n (OneCut.necessary test)

theorem spacing_law : SpacingLaw := by
  intro n s E w present far
  exact OneCut.spaced_out present far

theorem original_law : OriginalLaw := by
  intro b i early index
  exact Stripes.Fixed.fixed_sample early index

theorem escape_law : EscapeLaw := by
  intro bound
  exact Stripes.Fixed.escapes bound

end AllAtOnce
