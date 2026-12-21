import PaceTrial

/- How far must a genuine change move the exact pace? The unit
   gap for integers does the work. A particular previous reading
   attains the bound, and only that reading can do so. -/
noncomputable section
namespace PaceGap
open Pace PaceTrial Pattern
variable {t r f : ℕ}

def jump (t r f : ℕ) := |rate (t+1) (f+1) - rate r f|
def minimum (t : ℕ) : ℝ := 1/((t:ℝ)*(t+1))

theorem integer_gap {i j : ℕ} (h : i≠j) : 1≤|(i:ℝ)-j| := by
  rcases lt_or_gt_of_ne h with m|m
  · have v : (i:ℝ)+1 ≤ j := by exact_mod_cast m
    exact (show (1:ℝ)≤-((i:ℝ)-j) by linarith).trans (neg_le_abs _)
  have v : (j:ℝ)+1 ≤ i := by exact_mod_cast m
  exact (show (1:ℝ)≤(i:ℝ)-j by linarith).trans (le_abs_self _)

theorem per_reading (h : visible t) (a : armed t r f) :
    1/((t+1:ℝ)*r) ≤ jump t r f := by
  have p : 0<r := a.1.trans_le a.2.1
  have z : (f+1)*r≠(t+1)*f := by rw [Nat.mul_comm (t+1)]; exact Ne.symm (h r f a)
  have g := integer_gap z
  rw [jump,rate,rate,div_sub_div _ _ (by positivity) (by positivity),abs_div,
    abs_of_pos (by positivity : (0:ℝ)<(↑(t+1:ℕ):ℝ)*r),Nat.cast_add,Nat.cast_one]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast at g
  exact g

theorem lower (h : visible t) (a : armed t r f) : minimum t≤jump t r f := by
  have p : 0<r := a.1.trans_le a.2.1
  apply le_trans _ (per_reading h a)
  rw [minimum,mul_comm]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast a.2.2.1) (by positivity))

theorem final (q : f<t) :
    jump t t f = ((t:ℝ)-f)/((t:ℝ)*(t+1)) := by
  have pos : 0<t := by omega
  have p : (f:ℝ)<t := by exact_mod_cast q
  have eq : rate (t+1) (f+1)-rate t f = ((t:ℝ)-f)/((t:ℝ)*(t+1)) := by
    simp only [rate,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [jump,eq,abs_of_nonneg (div_nonneg (by linarith) (by positivity))]

theorem only (h : visible t) (a : armed t r f) :
    jump t r f=minimum t ↔ r=t ∧ f+1=t := by
  have p : 0<r := a.1.trans_le a.2.1
  have v := a.2.2.1
  constructor
  · intro e
    have q : r=t := by
      by_contra ne
      have g : (r:ℝ)<t := by exact_mod_cast (lt_of_le_of_ne v ne)
      have y : minimum t<1/((t+1:ℝ)*r) := by
        rw [minimum,mul_comm]
        exact one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_left g (by positivity))
      exact (ne_of_gt (y.trans_le (per_reading h a))) e
    subst r
    refine ⟨rfl,?_⟩
    rw [final a.2.2.2,minimum,div_left_inj₀ (by positivity)] at e
    exact_mod_cast (show (f:ℝ)+1=t by linarith)
  rintro ⟨rfl,l⟩
  rw [final a.2.2.2,minimum,div_left_inj₀ (by positivity)]
  have eq : (f:ℝ)+1=r := by exact_mod_cast l
  linarith

theorem attained (l : 2≤t) :
    armed t t (t-1) ∧ jump t t (t-1)=minimum t ∧ ways t (t-1)=t-1 := by
  refine ⟨⟨by omega,by omega,by omega,by omega⟩,?_,?_⟩
  · rw [final (by omega),minimum,Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
    ring
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,Nat.add_comm]
  exact Nat.choose_succ_self_right j

theorem seventeen :
    (∀ r f, armed 18 r f → 1/342≤jump 18 r f ∧
      (jump 18 r f=1/342 ↔ r=18 ∧ f=17)) ∧ ways 18 17=17 := by
  have u : minimum 18 = 1/342 := by norm_num [minimum]
  refine ⟨fun r f h => ?_,by decide⟩
  rw [← u,only nineteen h]
  exact ⟨lower nineteen h,by omega⟩

end PaceGap
