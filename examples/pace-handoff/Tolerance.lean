import PaceGap
import OrderedCost

/- An observer receives *one* noisy rate, with the candidate gap
   supplied separately. It could be the unchanged old rate of any
   armed input or the rate after the change on any other armed input.
   Compare closed error intervals. -/
noncomputable section
namespace Tolerance
open Pace PaceTrial PaceGap
variable {t r f s j : ℕ} {ε : ℝ}

def can_tell (t : ℕ) (ε : ℝ) :=
  ∃ read : ℝ → Bool, ∀ r f, armed t r f → ∀ x,
    (|x-rate r f|≤ε → read x=false) ∧ (|x-rate (t+1) (f+1)|≤ε → read x=true)

theorem cross (p : visible t) (a : armed t r f) (v : armed t s j) :
    minimum t ≤ |rate (t+1) (j+1)-rate r f| := by
  obtain ⟨l,x,y,z⟩ := a
  have u := v.2.2.2
  have pos : 0<r := by omega
  have prime := (PaceMeaning.criterion (by omega)).mp p
  have ne : (j+1)*r ≠ (t+1)*f := by
    intro eq
    have d : t+1 ∣ (j+1)*r := ⟨f,eq⟩
    rcases prime.dvd_mul.mp d with b|b
    · have := Nat.le_of_dvd (by omega : 0<j+1) b
      omega
    have := Nat.le_of_dvd pos b
    omega
  have g := integer_gap ne
  rw [rate,rate,div_sub_div _ _ (by positivity) (by positivity),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<(↑(t+1:ℕ):ℝ)*r)]
  push_cast at g ⊢
  apply le_trans _ (div_le_div_of_nonneg_right g (by positivity))
  rw [minimum,mul_comm]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast y) (by positivity))

theorem midpoint {a b : ℝ} (h : |b-a|≤2*ε) :
    ∃ x, |x-a|≤ε ∧ |x-b|≤ε := by
  rw [abs_sub_le_iff] at h
  refine ⟨(a+b)/2,?_,?_⟩ <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

theorem sharp (l : 2≤t) (positive : 0≤ε) :
    can_tell t ε ↔ visible t ∧ 2*ε<minimum t := by
  constructor
  · rintro ⟨read,h⟩
    have g (r f) (a : armed t r f) : 2*ε<jump t r f := by
      by_contra! z
      obtain ⟨x,p,q⟩ := midpoint z
      exact Bool.noConfusion (((h _ _ a x).1 p).symm.trans ((h _ _ a x).2 q))
    refine ⟨?_,?_⟩
    · intro r f a e
      have b := g r f a
      rw [jump,(equal a).mpr e,sub_self,abs_zero] at b
      linarith
    obtain ⟨a,eq,_⟩ := attained l
    exact eq ▸ g _ _ a
  rintro ⟨p,small⟩
  classical
  let on := fun x => ∃ r f, armed t r f ∧ |x-rate (t+1) (f+1)|≤ε
  refine ⟨fun x => decide (on x),?_⟩
  intro r f a x
  constructor
  · intro e
    apply decide_eq_false
    rintro ⟨s,j,h,z⟩
    have v := cross p a h
    have u := abs_sub_le (rate (t+1) (j+1)) x (rate r f)
    rw [abs_sub_comm _ x] at u
    exact small.not_ge (by linarith)
  exact fun h => decide_eq_true ⟨r,f,a,h⟩

theorem nineteen (positive : 0≤ε) : can_tell 18 ε ↔ ε<1/684 := by
  rw [sharp (by decide) positive,and_iff_right PaceTrial.nineteen]
  norm_num [minimum]
  constructor <;> intro <;> linarith

end Tolerance
