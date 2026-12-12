import clients.RankMoments

/-! A power of slack on the color rank can be absorbed in the separation
from a possible zero. The growth condition below is entirely integral. -/
noncomputable section
namespace CleanPeaches.SignMoments
open Finset ParityGraph WalkScale

theorem area_paid {H k : ℕ}
    (cap : energy H (actual H) ≤ 128*k^2*H^3) :
    HalfReturn.pay 1 (H^2) ≤ (10+24*k)*H^3 := by
  have sum : variation H ≤ 12*k*H^2 := by
    apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    apply (ParityGraph.square H).trans
    apply (Nat.mul_le_mul_left _ cap).trans
    have h := Nat.mul_le_mul_right (k^2*H^4) (by decide : 128 ≤ 144)
    linarith only [h]
  have side : ParityGraph.side H 1 ≤ variation H := by
    unfold ParityGraph.side variation
    apply sum_le_sum
    intro i _
    rw [one_mul,Int.toNat_le,Int.natCast_natAbs]
    exact le_abs_self _
  have first := (bit_bound (v:=1) (by decide) H).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (side.trans sum)) (H^2))
  apply (BinaryMatrix.fill (v:=1) (by decide) H).trans
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left H first) _).trans_eq (by ring)

theorem absorb {H N k : ℕ} {β : ℝ} (big : 1/2 < β) (hp : 0 < H) (kp : 0 < k)
    (bound : H^2 ≤ 16*N) (small : (k:ℝ) ≤ (H:ℝ)^(2*β-1)) :
    64*((↑(10+24*k:ℕ):ℝ)+5)*(N:ℝ)^(1/2:ℝ) ≤
      (2496*16^(β-1/2))*(N:ℝ)^β := by
  have np : 0 < (N:ℝ) := by
    have h : 0 < H^2 := by positivity
    exact_mod_cast (by omega : 0 < N)
  have rhs : (k:ℝ) ≤ 16^(β-1/2)*(N:ℝ)^(β-1/2) := by
    have v : (H:ℝ)^2 ≤ 16*N := by exact_mod_cast bound
    rw [←Real.mul_rpow (by norm_num) np.le]
    apply small.trans
    rw [show 2*β-1 = (↑(2:ℕ):ℝ)*(β-1/2) by norm_num;ring,Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) v (sub_nonneg.mpr big.le)
  push_cast
  have low : (1:ℝ) ≤ k := by exact_mod_cast kp
  have cap : 64*(10+24*(k:ℝ)+5) ≤ 2496*(16^(β-1/2)*(N:ℝ)^(β-1/2)) := by
    linarith only [low,rhs]
  apply (mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (N:ℝ)^((1:ℝ)/2))).trans_eq
  rw [mul_assoc,mul_assoc,← Real.rpow_add np,sub_add_cancel,mul_assoc]

def Near (ε : ℝ) : Prop := ∀ K : ℕ, ∃ H ≥ K, ∃ k : ℕ,
    0 < k ∧ (k:ℝ) ≤ (H:ℝ)^ε ∧ 2^H ≤ 2^k * count H

def EnergyAt (ε : ℝ) : Prop := ∀ K : ℕ, ∃ H ≥ K, ∃ k : ℕ,
    0 < k ∧ (k:ℝ) ≤ (H:ℝ)^ε ∧ energy H (actual H) ≤ 128*k^2*H^3

theorem fixed_of_energy {β : ℝ} (big : 1/2 < β) (rare : EnergyAt (2*β-1)) : Fixed 2 β := by
  refine ⟨2496*16^(β-1/2),by positivity,fun K ↦ ?_⟩
  obtain ⟨H,late,k,kp,small,many⟩ := rare (8*K+8)
  let N := H^2/8
  have le := Nat.le_self_pow (by decide : 2 ≠ 0) H
  have np : 0 < N := by unfold N;omega
  have high : 2*(2*(2*N)) ≤ H^2 := by unfold N;omega
  have bound : H^2 ≤ 16*N := by unfold N;omega
  have hp : 0 < H := by omega
  have bill := area_paid many
  exact ⟨N,by unfold N;omega,2/3,-1/3,0,by norm_num,⟨rfl,rfl⟩,
    (HalfReturn.paid (by decide) bill hp np high bound).trans (absorb big hp kp bound small)⟩

theorem fixed {β : ℝ} (big : 1/2 < β) (rare : Near (2*β-1)) : Fixed 2 β := by
  apply fixed_of_energy big
  intro K
  obtain ⟨H,late,k,kp,small,many⟩ := rare (max K 1)
  exact ⟨H,(le_max_left ..).trans late,k,kp,small,recover ((le_max_right ..).trans late) kp many⟩

theorem rh_of_energy_powers (h : ∀ ε : ℝ, 0 < ε → EnergyAt ε) : _root_.RiemannHypothesis := by
  apply rh_of_right
  intro s high _
  obtain ⟨β,big,le⟩ := exists_between high
  exact fixed_excludes (by linarith) (fixed_of_energy big (h _ (by linarith))) le

theorem rh_of_near (h : ∀ ε : ℝ, 0 < ε → Near ε) : _root_.RiemannHypothesis := by
  apply rh_of_right
  intro s high _
  obtain ⟨β,big,le⟩ := exists_between high
  exact fixed_excludes (by linarith) (fixed big (h _ (by linarith))) le

/-- k missing binary choices are allowed at grid size H. -/
def Budget : Prop := ∀ m : ℕ, 0 < m → ∃ H ≥ m, ∃ k : ℕ, 0 < k ∧ k^m ≤ H ∧
    2^H ≤ 2^k * count H

theorem near_iff : Budget ↔ ∀ ε : ℝ, 0 < ε → Near ε := by
  constructor
  · intro h ε p K
    obtain ⟨n,large⟩ := exists_nat_gt (1/ε)
    let m := max n (K+1)
    have pos : 0 < m := by dsimp [m];omega
    obtain ⟨H,late,k,kp,cap,many⟩ := h m pos
    refine ⟨H,by unfold m at late;omega,k,kp,?_,many⟩
    have one : (1:ℝ) ≤ H := by exact_mod_cast pos.trans_le late
    have big : 1 ≤ ε*m :=
      (div_le_iff₀' p).mp (large.le.trans (Nat.cast_le.mpr (le_max_left _ _)))
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) pos.ne').mp
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (show (k:ℝ)^m ≤ H by exact_mod_cast cap).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one big)
  intro h m mp
  obtain ⟨H,late,k,kp,small,many⟩ := h (1/m) (by positivity) m
  have power := pow_le_pow_left₀ (by positivity) small m
  rw [← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),
    Real.rpow_one] at power
  exact ⟨H,late,k,kp,by exact_mod_cast power,many⟩

theorem rh_of_budget (h : Budget) : _root_.RiemannHypothesis := rh_of_near (near_iff.mp h)

theorem forced (h : ¬_root_.RiemannHypothesis) :
    ∃ m : ℕ, 0 < m ∧ ∀ H ≥ m, ∀ k : ℕ, 0 < k → k^m ≤ H → 2^k * count H < 2^H := by
  by_contra! no
  exact h (rh_of_budget no)

theorem barrier {ε : ℝ} (p : 0 < ε) (h : Near ε)
    {s : ℂ} (high : (1+ε)/2 < s.re) : riemannZeta s ≠ 0 := by
  have small := fixed (show 1/2 < (1+ε)/2 by linarith) (by
    rw [show 2*((1+ε)/2)-1 = ε by ring]
    exact h)
  exact fixed_excludes (by linarith) small high

end CleanPeaches.SignMoments
