import Ballot

noncomputable section
namespace QuietShare
open Pattern Flow Settlement Moving Ballot FollowUp Finset

theorem mix (j : ℕ) (x : ℝ) (p : Test) (n H : ℕ) :
    subtotal p (Parking.blend j x) n H =
    (1-x)*((numerator p n:ℝ)*fair H) + x*subtotal p (stop j) n H := by
  unfold subtotal
  rw [numerator,Nat.cast_sum,sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  unfold Parking.blend
  ring

theorem stalled (p : Test) (n H : ℕ) : subtotal p (stop 0) n H =
    if p 0 0 then 1 else 0 := by
  rw [subtotal,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · cases e : p 0 0 <;> simp [votes,e,stop,ways,size]
  intro i _ ne
  simp [stop,ne]

theorem vote (p : Test) (n : ℕ) (x : ℝ) :
    rate p (Parking.blend 0 x) n =
      (1-x)*((numerator p n:ℝ)/2^n) + x*(if p 0 0 then 1 else 0) := by
  rw [rate,mix,stalled,fair,div_pow,one_pow,mul_one_div]

theorem waiting (n H : ℕ) (x : ℝ) : held (Parking.blend 0 x) n H =
    (1-x)*((2:ℝ)^n*fair H)+x := by
  let p : Test := fun _ _ => true
  have v : ∀ r, votes p r=size r := by
    intro r
    simp [votes,p,rows]
  have u : numerator p n=2^n := by
    rw [numerator,← Pattern.total]
    exact sum_congr rfl (fun r _ => v r)
  have e : held (Parking.blend 0 x) n H=subtotal p (Parking.blend 0 x) n H := by
    apply sum_congr rfl
    intro i _
    rw [v,observe]
  rw [e,mix,u,stalled]
  simp [p]

theorem approach {x : ℝ} (lo : 0≤x) (n : ℕ)
    {ε : ℝ} (pos : 0<ε) :
    ∃ H, n≤H ∧ held (Parking.blend 0 x) n H < x+ε := by
  have k : 0 < (2:ℝ)^n := by positivity
  obtain ⟨H,l,h⟩ := small n (div_pos pos k)
  have q := (lt_div_iff₀ k).mp h
  have p := mul_le_of_le_one_left (mul_nonneg k.le (Flow.pos H).le) (show 1-x≤1 by linarith)
  refine ⟨H,l,?_⟩
  rw [waiting]
  linarith

theorem quiet_probability (x : ℝ) (n : ℕ) :
    observe (Parking.blend 0 x) n 0=(1-x)*fair n+x := by
  simp [observe,Parking.blend,stop,size]

end QuietShare
