import Through137
open Window.OddSurvey Window.Warning Window.K Window.High
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace OddThrough

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def oddK (k : Nat) := Odd k
def warns (n k : Nat) := Extra n k
def reads (n k : Nat) := ways n k
def passes (d x : Nat) := 2^d ∣ x
def edge : Nat := 0xfe46f7ee8b9d84ab80db2c3ac34dfaf291e684de9944981d9063ed1adfc7db87484

def SurveyLaw : Prop :=
allN (fun k => allN (fun n => implies (leN 5 k) (implies (leN k 137)
  (implies (oddK k) (iffP (warns n k) (eqN n (nextN (timesN 2 k))))))))

def EdgeLaw : Prop :=
allN (fun n => implies (leN n edge) (iffP (passes 274 (reads n 137))
  (either (eqN n 275) (eqN n edge))))

def RejectionLaw : Prop :=
negP (warns edge 137)

theorem survey_law : SurveyLaw := by
  exact Window.OddSurvey.odd_high

theorem edge_law : EdgeLaw := by
  intro n h
  change n ≤ edge at h
  change 2^274 ∣ ways n 137 ↔ n=275 ∨ n=edge
  constructor
  · intro D
    obtain ⟨a,ha,e⟩ := Window.OddSurvey.narrow_hit n D
    have low : n < 2^273 := lt_of_le_of_lt h (by decide +kernel)
    have key : n = a%2^273 := (Nat.mod_eq_of_lt low).symm.trans e
    have filter : proposed.all (fun x =>
        decide (x%2^273 ≤ edge → clears (x%2^273) 137 (2^274) →
          x%2^273 = 275 ∨ x%2^273 = edge)) = true := by decide +kernel
    rw [← Window.High.clears_iff] at D
    rw [key] at h D ⊢
    exact (of_decide_eq_true ((List.all_eq_true.mp filter) a ha)) h D
  · rintro (rfl | rfl) <;> rw [← Window.High.clears_iff] <;> decide +kernel

theorem rejection_law : RejectionLaw := by
  intro H
  have e := (Window.OddSurvey.one_hundred_thirty_seven edge).mp H
  exact (by decide +kernel : edge ≠ 275) e

end OddThrough
