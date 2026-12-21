import TwoPaths

/- A transfer at length i+3 draws one unit from the recent hold
   and adds one to the first. A later hold with the opposite effect
   can never make the population negative. -/
noncomputable section
namespace Whole
open GapWord Finset Tilt TwoPaths
variable {i N : ℕ} {p : Word}

theorem initial (N : ℕ) (p : Word) (t : p.length≤3) : factor N p=1 := by
  rw [factor,sum_eq_zero,add_zero]
  intro j _
  exact untouched _ _ ((width j).1.trans (width j).2.symm) _ (by rw [(width j).1];omega)

theorem active (v : i≤N) : factor N (first i)=(i:ℝ)+1 := by
  induction i with
  | zero =>
    rw [initial N _ (by rw [(width 0).1]),Nat.cast_zero,zero_add]
  | succ i ih =>
    have e : first (i+1)=true::first i := by
      rw [first,first,List.replicate_succ,List.cons_append]
    rw [e,update,at_first v,ih (by omega)]
    simp [sign]

theorem pure (N i : ℕ) : factor N (List.replicate i true)=1 := by
  induction i with
  | zero => exact initial _ _ (by simp)
  | succ i ih =>
    have z : shift N (List.replicate i true)=0 := by
      by_contra h
      obtain ⟨j,_,e|e⟩ := point h
      · have bad : false ∈ List.replicate i true := by rw [e];simp [first]
        simp at bad
      have bad : false ∈ List.replicate i true := by rw [e];simp [recent]
      simp at bad
    rw [List.replicate_succ,update,z,mul_zero,add_zero,ih]

theorem fixed (N i : ℕ) : factor N (recent i)=1 := by
  have z : shift N (false::List.replicate (i+1) true)=0 := by
    by_contra h
    obtain ⟨j,_,e|e⟩ := point h
    · simp [first,List.replicate_succ] at e
    simp [recent] at e
  rw [recent,update,z,mul_zero,add_zero,update,pure]
  have a := pure N (i+2)
  rw [List.replicate_succ,update,pure] at a
  simp [sign] at a
  simp [a]

theorem indivisible (N : ℕ) (p : Word) :
    ∃ j : ℕ, factor N p=(j:ℝ) := by
  induction p with
  | nil => exact ⟨1,by rw [initial _ _ (by simp),Nat.cast_one]⟩
  | cons b p ih =>
    rw [update]
    by_cases h : shift N p=0
    · rw [h,mul_zero,add_zero]
      exact ih
    obtain ⟨i,l,rfl|rfl⟩ := point h
    · rw [active l.le,at_first l]
      cases b
      · exact ⟨i,by simp [sign]⟩
      exact ⟨i+2,by simp [sign];ring⟩
    rw [fixed,at_recent l]
    cases b
    · exact ⟨2,by norm_num [sign]⟩
    exact ⟨0,by norm_num [sign]⟩

theorem nonnegative (N : ℕ) (p : Word) : 0≤factor N p := by
  obtain ⟨j,g⟩ := indivisible N p
  rw [g]
  positivity

end Whole
