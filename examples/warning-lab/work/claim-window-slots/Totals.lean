import Names

noncomputable section
namespace Window.Slots
open Window.Warning Window.K Window.Difference Finset

-- Standard binomial coefficients and an explicit non-saturation condition.
def rowsOf (k : ℕ) : Set ℕ := {n | k<n ∧
  ∃ b : ℕ, (∑ j ∈ range (k+1), n.choose j) = 2^b}

theorem ordinary (n k : ℕ) : ways n k = ∑ j ∈ range (k+1), n.choose j := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment,to_choose,sum_range_succ,ih]

theorem paid_warning (n k : ℕ) : n∈rowsOf k ↔ Extra n k := by
  rw [power_iff,ordinary]
  rfl

-- Include finiteness and a positive lower bound explicitly. Set.ncard
-- on its own reports zero for infinite sets.
def Between (k b : ℕ) := (rowsOf k).Finite ∧ 1 ≤ (rowsOf k).ncard ∧ (rowsOf k).ncard ≤ b

theorem by_samples {k b : ℕ}
    (h : ∀ s : Finset ℕ, (∀ n∈s, Extra n k) → s.card≤b) : Between k b := by
  have sub (s : Finset ℕ) (u : (s : Set ℕ) ⊆ rowsOf k) : s.card≤b :=
    h s fun n mem => (paid_warning _ _).mp (u mem)
  have fin : (rowsOf k).Finite := by
    by_contra bad
    obtain ⟨s,u,e⟩ := Set.Infinite.exists_subset_card_eq bad (b+1)
    have := sub s u
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  have mem : 2*k+1∈fin.toFinset :=
    fin.mem_toFinset.mpr ((paid_warning _ _).mpr (halfway _))
  exact ⟨card_pos.mpr ⟨_,mem⟩,sub _ fin.coe_toFinset.subset⟩

theorem all_large (k : ℕ) (hk : 16≤k) : Between k (ceiling k) :=
  by_samples (global_bound hk)

theorem three_lists : Between 16 17 ∧ Between 18 19 ∧ Between 20 21 :=
  ⟨by_samples seventeen,by_samples nineteen,by_samples twenty_one⟩

def slot16 (n : ℕ) : Fin 17 :=
  if n=33 then ⟨16,by decide⟩ else ⟨n%16,by omega⟩

theorem slot16_inj : Set.InjOn slot16 (rowsOf 16) := by
  intro x hx y hy e
  have a := congrArg Fin.val e
  by_cases ex : x=33
  · by_cases ey : y=33
    · exact ex.trans ey.symm
    simp only [slot16,ite_eq_left ex,ite_eq_right ey] at a
    omega
  by_cases ey : y=33
  · simp only [slot16,ite_eq_left ey,ite_eq_right ex] at a
    omega
  apply low_four x y ((paid_warning _ _).mp hx) ((paid_warning _ _).mp hy) ex ey
  change x%16=y%16
  simpa only [slot16,ite_eq_right ex,ite_eq_right ey] using a

end Window.Slots
