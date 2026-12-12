import clients.PrimeKey

/-! The exact prime average is the number of ordered pairs of edges
with identical keys, summed separately over the H graphs. -/
namespace CleanPeaches.PrimeSigns
open Finset

def equalKeys (G : Finset Edge) : ℕ :=
  ∑ e ∈ G, ∑ f ∈ G, if key e = key f then 1 else 0

def average (H : ℕ) : ℕ := ∑ t ∈ range H, equalKeys (ParityGraph.graphs H t)

theorem local_mean (H n : ℕ) :
    ∑ S ∈ masks H, (imbalance (ParityGraph.edges H n) S).natAbs ^ 2 =
      (masks H).card * equalKeys (ParityGraph.edges H n) := by
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_sum,Nat.cast_pow,Int.natCast_natAbs,sq_abs,
    Nat.cast_mul,equalKeys,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [imbalance,sq,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun f hf ↦ pair_average he hf

theorem exact_mean (H : ℕ) :
    ∑ S ∈ masks H, energy H S = (masks H).card * average H := by
  unfold energy average
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun t _ ↦ local_mean _ _

theorem larger (H : ℕ) : ParityGraph.totalEdges H ≤ average H := by
  apply sum_le_sum
  intro t _
  let G := ParityGraph.graphs H t
  change G.card ≤ equalKeys G
  have one : G.card = ∑ _e ∈ G, (1:ℕ) := by simp
  rw [one]
  unfold equalKeys
  refine sum_le_sum fun e he ↦ ?_
  have h := single_le_sum (f:=fun f ↦ if key e = key f then (1:ℕ) else 0)
    (fun _ _ ↦ Nat.zero_le _) he
  simpa using h

theorem moment_average {H k : ℕ} (hp : 0 < H) (kp : 0 < k) :
    average H ^ k ≤ factor k * H^(3*k+1) := by
  let M := (masks H).card
  have pos : 0 < M := by unfold M;rw [size];positivity
  have real : 0 < (M:ℝ) := by positivity
  have h := (convexOn_pow (𝕜:=ℝ) k).map_sum_le (t:=masks H)
    (w:=fun _ ↦ 1/(M:ℝ)) (p:=fun S ↦ (energy H S:ℝ)) (fun _ _ ↦ by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_one_div];exact div_self real.ne')
    (fun _ _ ↦ Set.mem_Ici.mpr (by positivity))
  simp only [smul_eq_mul,one_div,←div_eq_inv_mul,←Finset.sum_div] at h
  have avg := congrArg (fun n : ℕ ↦ (n:ℝ)) (exact_mean H)
  push_cast at avg
  rw [avg,mul_div_cancel_left₀ _ real.ne',le_div_iff₀ real,mul_comm] at h
  have nn : M * average H ^ k ≤ ∑ S ∈ masks H, energy H S ^ k := by exact_mod_cast h
  exact le_of_mul_le_mul_left ((nn.trans (all_graphs hp kp)).trans_eq (mul_assoc ..)) pos

theorem rh_of_average {C : ℕ}
    (cheap : ∀ K : ℕ, ∃ H ≥ K, score H ≤ C*average H) :
    _root_.RiemannHypothesis := by
  apply rh_of_moments (d:=0)
  intro k kp
  refine ⟨C^k*factor k,fun K ↦ ?_⟩
  obtain ⟨H,late,ok⟩ := cheap (max K 1)
  refine ⟨H,(le_max_left ..).trans late,(Nat.pow_le_pow_left ok k).trans ?_⟩
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (moment_average ((le_max_right ..).trans late) kp)

end CleanPeaches.PrimeSigns
