import Schedule27
import New.Reduction.Zeros.PrimeNumberTheorem

/-! Fix the very same series in both orders of observation. -/
namespace Twist27
open New Real Filter Topology Finset
noncomputable section
variable {q : ℕ} [NeZero q] {d : ℕ → Parameters}

def step (q : ℕ) [NeZero q] (P : Parameters) (v : ℝ) : ℝ :=
  primeRemainder P.d q (exp v) - primeRemainder P.d q (exp (v+1))

theorem decay (P : Parameters) (hq : P.q₀ = q) :
    Tendsto (fun v ↦ primeRemainder P.d q (exp v)) atTop (𝓝 0) := by
  have odd : P.d ≠ 2 := by have := seven P; omega
  have bound := eventually_abs_primeRemainder_exp_le_inv_pow odd (classData P hq).2.2.symm 1
  have limit : Tendsto (fun v : ℝ ↦ 1/v^1) atTop (𝓝 0) := by
    simpa only [pow_one,one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using limit.neg)
    limit ?_ ?_
  · exact bound.mono fun _ h ↦ (abs_le.mp h).1
  · exact bound.mono fun _ h ↦ (abs_le.mp h).2

theorem time_first (P : Parameters) (hq : P.q₀ = q) :
    Tendsto (step q P) atTop (𝓝 0) := by
  have low := decay P hq
  have high := low.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  unfold step
  simpa only [sub_zero,Function.comp_def,id_eq] using low.sub high

theorem silent_step (P : Parameters) {n : ℕ} (zero : ∀ k ≤ n, lambdaKResidueClass P.d q k = 0)
    {v : ℝ} (b : exp (v+1) ≤ n) : step q P v = 1/q.totient := by
  have vanish (r : ℕ) (y : ℝ) (le : y ≤ n) : lambdaKSum P.d q r y = 0 := by
    unfold lambdaKSum
    rw [sum_eq_zero,zero_div]
    exact fun k hk ↦ by
      rw [zero k ((mem_Icc.mp hk).2.trans (Nat.floor_le_of_le le)),zero_div,zero_mul]
  have first := (exp_le_exp.mpr (by linarith : v ≤ v+1)).trans b
  rw [step,primeRemainder,primeRemainder,vanish _ _ first,vanish _ _ first,
    vanish _ _ b,vanish _ _ b,log_exp,log_exp]
  ring

theorem primes_first (h : Series q d) (v : ℝ) :
    ∀ᶠ n : ℕ in atTop, step q (d n) v = 1/q.totient := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp (v+1)))] with n hn
  exact silent_step _ (h.silent n) hn

theorem opposite (h : Series q d) :
    (∀ n, Tendsto (step q (d n)) atTop (𝓝 0)) ∧
    (∀ v, Tendsto (fun n ↦ step q (d n) v) atTop (𝓝 (1/q.totient))) ∧
    (0:ℝ) < 1/q.totient := by
  refine ⟨fun n ↦ time_first _ (h.modulus n),fun v ↦ ?_,?_⟩
  · exact tendsto_const_nhds.congr' ((primes_first h v).mono fun _ e ↦ e.symm)
  · exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _)))

/-- Even after all twists pass one fixed box, a uniform deadline fails
for an absolute bound on this exact difference of centered readings. -/
theorem no_deadline (h : Series q d) {β : ℝ} (above : 1/2 < β) (H : ℝ) :
    ¬ ∀ᶠ v : ℝ in atTop, ∀ n : ℕ, Clear q β H (d n) →
      |step q (d n) v| ≤ 1/(2*q.totient) := by
  intro uniform
  obtain ⟨v,b⟩ := uniform.exists
  obtain ⟨n,e,good⟩ := ((primes_first h v).and (h.box above H)).exists
  have bad := b n good
  rw [e,abs_of_pos (opposite h).2.2] at bad
  have fact : (1:ℝ)/(2*q.totient) = (1/q.totient)/2 := by ring
  linarith only [fact,bad,(opposite h).2.2]

end
end Twist27
