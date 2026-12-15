import Transfer
import NextPower
import CleanPeaches.Translation.ResidueUse

/-! Each discrepancy on nonempty records is detected by a prime power
dividing the modulus where it was seen. A failed existence test must
be treated separately. -/
namespace PrimeWorkshop.PrimeTest
open CleanPeaches.Residue

def Breaks (s t : Class) (m : ℕ) :=
  ∃ r, forces (some s) m r ∧ ¬forces (some t) m r

theorem contrast (s t : Class) (m : ℕ) :
    Breaks s t m ↔ m ∣ s.period ∧ ¬m ∣ Nat.gcd t.period (gap s.base t.base) := by
  simp only [Breaks,forces,ne_eq,Option.some_ne_none,not_false_eq_true,true_and,agree,
    Nat.dvd_gcd_iff,gap_iff]
  grind

theorem detects {s t : Class} {m : ℕ} (h : Breaks s t m) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k ∣ m ∧ Breaks s t (p^k) := by
  obtain ⟨d,e⟩ := (contrast ..).mp h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at e
  push Not at e
  obtain ⟨p,k,prime,dv,no⟩ := e
  have pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at no)
  exact ⟨p,k,prime,pos,dv,(contrast ..).mpr ⟨dv.trans d,no⟩⟩

theorem earliest {s t : Class} {m : ℕ} (hm : 0 < m) (h : Breaks s t m)
    (least : ∀ i, 0 < i → Breaks s t i → m ≤ i) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p^k := by
  obtain ⟨p,k,prime,pos,div,witness⟩ := detects h
  exact ⟨p,k,prime,pos,le_antisymm (least _ (pow_pos prime.pos _) witness) (Nat.le_of_dvd hm div)⟩

/-- A canonical representative list. Its entries are arithmetic
generators and need not have occurred among the original witnesses. -/
def generators : Record → List ℕ
  | none => []
  | some c => [c.base,c.base+c.period]

theorem generate (s : Record) : summarize (generators s) = s := by
  cases s with
  | none => rfl
  | some c =>
    rw [generators,Shape.two,show gap c.base (c.base+c.period) = c.period by unfold gap;omega]
    exact congrArg some (Class.ext rfl c.normalized)

theorem transform (f : ℕ → ℕ) (h : Shape.Affine f ∨ Shape.Four f) (xs : List ℕ) :
    summarize ((generators (summarize xs)).map f) = summarize (xs.map f) :=
  (Shape.classification f).mpr h _ _ (generate _)

def wave (n : ℕ) := if n%4 ≤ 2 then n%4 else 1

theorem wave_safe : Shape.Safe wave := by
  apply (Shape.classification ..).mpr
  right
  exact ⟨⟨1,fun n => by unfold gap wave;split_ifs <;> omega⟩,
    fun n => by unfold wave; rw [Nat.add_mod_right]⟩

theorem square_loses :
    summarize [1,2] = summarize [1,2,3] ∧
    forces (summarize ([1,2].map fun i => i^2)) 3 1 ∧
    ¬forces (summarize ([1,2,3].map fun i => i^2)) 3 1 := by
  rw [correct,correct]
  decide +kernel

theorem depth_example : summarize [450,300] = some (make 150 0) ∧
    summarize [450,300,180] = some (make 30 0) := by decide +kernel

theorem hidden68 : summarize [54,62] = some (make 8 6) ∧
    summarize [54,62,68] = some (make 2 0) ∧
    ∀ m : ℕ, 0 < m → (Breaks (make 8 6) (make 2 0) m ↔ m = 4 ∨ m = 8) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro m pos
  rw [contrast]
  change m ∣ 8 ∧ ¬ m ∣ 2 ↔ _
  by_cases low : m ≤ 8
  · interval_cases m <;> decide
  · have := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 8) (lt_of_not_ge low)
    simp [this]
    omega

end PrimeWorkshop.PrimeTest
