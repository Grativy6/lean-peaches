import Retained

/- Online settlement. Local gains are measured in the original units
   before they leak. Pulse 16 may use only the declared message from 15
   and its own event. Reading the existing battery would be another input. -/
noncomputable section
namespace OneFlag
open Battery Retained Skip Payout Drain ExamplePrice

structure Scheme (S : Type) where
  send : Bool → S
  early : Bool → ℝ
  late : S → Bool → ℝ
  safeA : ∀ i, 0 ≤ early i ∧ early i ≤ Battery.amount i 4
  safeB : ∀ s j, 0 ≤ late s j ∧ late s j ≤ Battery.amount j 4

variable {S : Type}
def kept (s : Scheme S) (m : Mask) :=
  base + s.early m.no15 * unitPrice * speed^2 +
    s.late (s.send m.no15) m.no16 * unitPrice * speed

theorem never_borrows (s : Scheme S) : funded (kept s) := by
  intro m
  obtain ⟨l,u⟩ := s.safeA m.no15
  obtain ⟨r,v⟩ := s.safeB (s.send m.no15) m.no16
  have p := Ten.price_pos
  have q := Ten.speed_pos
  have low := mul_nonneg (mul_nonneg l p.le) (sq_nonneg speed)
  have high := mul_nonneg (mul_nonneg r p.le) q.le
  have ux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u p.le) (sq_nonneg speed)
  have vx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v p.le) q.le
  rw [kept,law]
  constructor
  · linarith [enough]
  · unfold a b Battery.amount at *
    split_ifs at * <;> linarith only [ux,vx]

theorem forget {s : Scheme S} (eq : s.send false = s.send true) : separate (kept s) := by
  refine ⟨fun i => base + s.early i * unitPrice * speed^2,
    fun j => s.late (s.send false) j * unitPrice * speed,?_⟩
  rintro ⟨i,j⟩
  cases i <;> simp [kept,eq]

/-- Even one positive gain on an anonymous skip requires both distinct
    messages. The bound includes any side signal the second action uses. -/
theorem needs_bit {s : Scheme S} (p : anonymous (kept s)) {m : Mask}
    (gain : base < kept s m) : Function.Injective s.send := by
  have ne : s.send false ≠ s.send true :=
    fun h => gain.not_ge (separate_ceiling (forget h) p (never_borrows s) m)
  intro i j eq
  cases i <;> cases j
  · rfl
  · exact (ne eq).elim
  · exact (ne eq.symm).elim
  · rfl

def flag : Scheme Bool where
  send i := i
  early i := Battery.amount i 4
  late i j := if i then 0 else Battery.amount j (4*speed)
  safeA := by intro i; cases i <;> norm_num [Battery.amount]
  safeB := by
    intro i j
    cases i <;> cases j <;> norm_num [Battery.amount,speed,Tubes.rate,Cross.splitRate,Tubes.S]

theorem realize (m : Mask) : kept flag m = ceiling m := by
  rcases m with ⟨i,j⟩
  cases i <;> cases j <;> simp [kept,flag,Battery.amount,ceiling,a]
  ring

theorem tight :
    anonymous (kept flag) ∧
    (∀ (U : Type) (s : Scheme U), anonymous (kept s) → ∀ m, kept s m ≤ kept flag m) ∧
    ∀ m, m ≠ normal → kept flag m - base = a := by
  have h : kept flag = ceiling := funext realize
  rw [h]
  exact ⟨best.2,fun _ s p m => upper (never_borrows s) p m,fun _ n => advantage n⟩

theorem one_state (s : Scheme Unit) (p : anonymous (kept s)) :
    ∀ m, kept s m ≤ base :=
  separate_ceiling (forget (Subsingleton.elim _ _)) p (never_borrows s)

/-- If use of this private signal costs c pJ of the saved amount at
    the meter, break-even is exact. This is an accounting parameter. -/
theorem break_even {m : Mask} (skip : m ≠ normal) (c : ℝ) :
    (base < kept flag m - c ↔ c < a) ∧
    (charge ≤ kept flag m - c ↔ c ≤ base+a-charge) := by
  rw [realize,skipped skip]
  constructor <;> constructor <;> intro h <;> linarith

theorem price_in_fJ : 2.38694 < a*1000 ∧ a*1000 < 2.38695 := by
  constructor <;> linarith [prices.1,prices.2.1]

end OneFlag
