import Clone

/-! Fix an entire sequence before asking about the zero. The boxes grow
and the weights can be silent through any prescribed finite horizons. -/
namespace Twist27
open New Quiet24 Filter Real Topology
noncomputable section
variable {q : ℕ} [NeZero q]

def edge (n : ℕ) : ℝ := 1/2 + 1/((n:ℝ)+1)

theorem edge_gt (n : ℕ) : 1/2 < edge n :=
  lt_add_of_pos_right _ (by positivity)

theorem edge_limit : Tendsto edge atTop (𝓝 (1/2)) := by
  unfold edge
  simpa only [add_zero] using
    (tendsto_const_nhds (x:=(1/2:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

structure Series (q : ℕ) [NeZero q] (d : ℕ → Parameters) : Prop where
  modulus : ∀ n, (d n).q₀ = q
  all_twists : ∀ n, Clear q (edge n) n (d n)
  silent : ∀ n, ∀ k ≤ n, lambdaKResidueClass (d n).d q k = 0
  growth : StrictMono (fun n ↦ (d n).d)

theorem prepare (hq : 18480 ∣ q) (n horizon X : ℕ) :
    ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧ Clear q (edge n) n R ∧
      ∀ k ≤ horizon, lambdaKResidueClass R.d q k = 0 := by
  obtain ⟨P,h,large,quiet⟩ := Quiet24.silent hq horizon horizon
  obtain ⟨R,e,far,good,agree⟩ := clone P h (edge_gt n) n X
  refine ⟨R,e,far,good,fun k le ↦ ?_⟩
  have hi : P.d ≤ P.d ^ 2 := by
    simpa using Nat.pow_le_pow_right P.d_prime.pos (by decide : 1 ≤ 2)
  exact (agree k ((le.trans_lt large).trans_le hi)).trans (quiet k le)

/-- Both lower limits on the auxiliary primes and required lengths of
the initial zero records may be set before making any choice. -/
theorem build (hq : 18480 ∣ q) (limit length : ℕ → ℕ) :
    ∃ d : ℕ → Parameters, Series q d ∧ ∀ n, limit n < (d n).d ∧
      ∀ k ≤ length n, lambdaKResidueClass (d n).d q k = 0 := by
  choose a e large good empty using fun n X ↦
    prepare hq n (max n (length n)) (max (limit n) X)
  let d : ℕ → Parameters := Nat.rec (a 0 0) fun n P ↦ a (n+1) P.d
  have prev (n : ℕ) : ∃ x, d n = a n x := by
    cases n with
    | zero => exact ⟨0,rfl⟩
    | succ n => exact ⟨(d n).d,rfl⟩
  have facts (n : ℕ) : (d n).q₀ = q ∧ limit n < (d n).d ∧ Clear q (edge n) n (d n) ∧
      ∀ k ≤ max n (length n), @lambdaKResidueClass (d n).d ⟨(d n).d_prime⟩ q k = 0 := by
    obtain ⟨x,h⟩ := prev n
    rw [h]
    exact ⟨e n x,(le_max_left ..).trans_lt (large n x),good n x,empty n x⟩
  refine ⟨d,⟨fun n ↦ (facts n).1,fun n ↦ (facts n).2.2.1,
    fun n k le ↦ (facts n).2.2.2 k (le.trans (le_max_left ..)),?_⟩,
    fun n ↦ ⟨(facts n).2.1,fun k le ↦ (facts n).2.2.2 k (le.trans (le_max_right ..))⟩⟩
  exact strictMono_nat_of_lt_succ fun n ↦ (le_max_right ..).trans_lt (large (n+1) (d n).d)

theorem exists_series (hq : 18480 ∣ q) : ∃ d : ℕ → Parameters, Series q d := by
  obtain ⟨d,h,_⟩ := build hq (fun n ↦ 2^n) id
  exact ⟨d,h⟩

theorem Series.box {d : ℕ → Parameters} (h : Series q d)
    {β : ℝ} (above : 1/2 < β) (H : ℝ) : ∀ᶠ n : ℕ in atTop, Clear q β H (d n) := by
  filter_upwards [edge_limit.eventually (gt_mem_nhds above),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop H)] with n l r
  exact fun ξ s re im ↦ h.all_twists n ξ s (l.le.trans re) (im.trans r)

end
end Twist27
