import clients.SignedTransfer

/-! Apply the original 2x-y reading directly to the two walks.
Pay only one sign at a time, on the larger square. -/
namespace CleanPeaches.HalfReturn
open Finset MeanTest SignedTent

def delta (n : ℕ) := 2*walk (n/2) - walk n

def pay (v : ℤ) (N : ℕ) := ∑ n ∈ range N, (v * delta n).toNat

theorem as_row (v : ℤ) (i : ℕ) :
    WalkScale.row 2 (2*v) (-v) i = (v:ℝ)*(delta i:ℝ) := by
  rw [WalkScale.row,WalkScale.walk,WalkScale.walk,delta,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,walk_cast,walk_cast]
  ring

theorem side_eq (v : ℤ) (N : ℕ) :
    side 2 (2*v) (-v) N = (pay v N:ℝ) := by
  rw [side,pay,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [as_row,← Int.cast_natCast (R:=ℝ),Int.toNat_eq_max,Int.cast_max,Int.cast_mul,
    Int.cast_zero,max_comm]

theorem absolute {v : ℤ} (unit : |v| = 1) {H N : ℕ} (np : 0 < N) (le : 2*H ≤ N) :
    (∑ i ∈ range H, |(delta i:ℝ)|) ≤ 12*(pay v N:ℝ)+60*N := by
  have h := transfer (by decide : 0 < 2) np le (2*v) (-v)
  have norm : |(v:ℝ)| = 1 := by exact_mod_cast unit
  rw [side_eq,full,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),norm] at h
  simp only [as_row,abs_mul,norm,one_mul,Nat.cast_ofNat] at h
  linarith only [h]

theorem geometry {H N : ℕ} (short : H^2 ≤ 16*N) :
    (H:ℝ)^3 ≤ 64*(N:ℝ)*Real.sqrt N := by
  have cap : (H:ℝ)^2 ≤ 16*N := by exact_mod_cast short
  have le : (H:ℝ) ≤ 4*Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [cap]
  rw [pow_succ]
  exact (mul_le_mul cap le (by positivity) (by positivity)).trans_eq (by ring)

theorem paid {H N C : ℕ} {v : ℤ} (unit : |v| = 1) (ok : pay v (H^2) ≤ C*H^3)
    (hp : 0 < H) (np : 0 < N) (late' : 2*(2*(2*N)) ≤ H^2) (maxH : H^2 ≤ 16*N) :
    WalkScale.scatter (WalkScale.row 2 (2/3) (-1/3)) 0 (2*(2*N)) ≤
      64*((C:ℝ)+5)*(N:ℝ)^(1/2:ℝ) := by
  have upper := absolute unit (by positivity : 0 < H^2) late'
  have spend : (pay v (H^2):ℝ) ≤ C*(H:ℝ)^3 := by exact_mod_cast ok
  have pow : (H:ℝ)^2 ≤ (H:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  have g := geometry maxH
  have total : ∑ i ∈ range (2*(2*N)), |(delta i:ℝ)| ≤
      12*(C+5)*(64*(N:ℝ)*Real.sqrt N) := by
    rw [Nat.cast_pow] at upper
    linarith only [upper,spend,pow,mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (C:ℝ)+5)]
  have one (i : ℕ) : |WalkScale.row 2 (2/3) (-1/3) i - 0| = |(delta i:ℝ)| / 3 := by
    have eq : WalkScale.row 2 (2/3) (-1/3) i = (delta i:ℝ)/3 := by
      rw [WalkScale.row,WalkScale.walk,WalkScale.walk,delta,Int.cast_sub,Int.cast_mul,
        Int.cast_ofNat,walk_cast,walk_cast]
      ring
    rw [sub_zero,eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  rw [WalkScale.scatter,WalkScale.mass,← Real.sqrt_eq_rpow,div_le_iff₀ (by positivity)]
  simp only [one,← Finset.sum_div,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [total]

theorem fit {C : ℕ} (cheap : ∀ K : ℕ, ∃ H ≥ K, ∃ v : ℤ, |v| = 1 ∧ pay v (H^2) ≤ C*H^3) :
    WalkScale.Fixed 2 (1/2) := by
  refine ⟨64*(C+5),by positivity,fun K ↦ ?_⟩
  obtain ⟨H,late,v,unit,ok⟩ := cheap (8*K+8)
  let N := H^2/8
  have big := Nat.le_self_pow (by decide : 2 ≠ 0) H
  have np : 0 < N := by unfold N;omega
  refine ⟨N,by unfold N;omega,2/3,-1/3,0,by norm_num,⟨rfl,rfl⟩,?_⟩
  exact paid unit ok (by omega) np (by unfold N;omega) (by unfold N;omega)

theorem rh_of_signed_area {C : ℕ}
    (cheap : ∀ K : ℕ, ∃ H ≥ K, ∃ v : ℤ, |v| = 1 ∧ pay v (H^2) ≤ C*H^3) :
    _root_.RiemannHypothesis :=
  WalkScale.rh_of_signed (fit cheap)

end CleanPeaches.HalfReturn
