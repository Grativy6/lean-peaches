import Savings
import Mathlib.NumberTheory.Chebyshev

/- A uniform statement in terms of the ordinary LCM. The exceptional
   factor four is necessary at each all-ones allowance, including three.
   Every other odd allowance at least three can use the LCM itself. -/
namespace Window.Block
open Window.K Window.Warning Finset

theorem common_split (m c : ℕ) :
    Odd.common m ∣ c ↔ ∀ j ≤ m, 2*j+1 ∣ c := by
  induction m with
  | zero => simp [Odd.common]
  | succ m ih =>
    rw [Odd.common,Nat.lcm_dvd_iff,ih]
    constructor
    · rintro ⟨low,top⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with eq|lt
      · rwa [eq,show 2*(m+1)+1=2*m+3 by omega]
      · exact low _ (by omega)
    · intro h
      exact ⟨fun j hj => h _ (by omega),by rw [show 2*m+3=2*(m+1)+1 by omega];exact h _ le_rfl⟩

theorem coprime_common (m : ℕ) : Nat.Coprime 2 (Odd.common m) := by
  apply Nat.coprime_two_left.mpr
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
  intro bad
  exact (Nat.not_even_iff_odd.mpr (odd_denom m))
    (even_iff_two_dvd.mpr (dvd_trans bad (Odd.common_dvd_product m)))

theorem lcm_split (m : ℕ) :
    Nat.lcmUpto (2*m+1) = Odd.common m * 2^(2*m+1).log2 := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨pos,le⟩ := mem_Icc.mp hi
    obtain ⟨t,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : i ≠ 0)
    have lp : w ≤ 2*m+1 := (Nat.le_of_dvd pos (dvd_of_mul_left_eq _ e.symm)).trans le
    have power : 2^t ≤ 2*m+1 := (Nat.le_of_dvd pos ⟨w,e⟩).trans le
    have hd := (Nat.le_log2 (by omega : 2*m+1 ≠ 0)).mpr power
    obtain ⟨j,rfl⟩ := odd
    rw [id,e,Nat.mul_comm]
    exact Nat.mul_dvd_mul ((common_split _ _).mp (dvd_refl (Odd.common m)) j (by omega))
      (Nat.pow_dvd_pow _ hd)
  · apply ((coprime_common m).symm.pow_right _).mul_dvd_of_dvd_of_dvd
    · rw [common_split]
      intro j hj
      exact Finset.dvd_lcm (s:=Icc 1 (2*m+1)) (f:=id) (b:=2*j+1)
        (mem_Icc.mpr ⟨by omega,by omega⟩)
    · exact Finset.dvd_lcm (s:=Icc 1 (2*m+1)) (f:=id) (b:=2^(2*m+1).log2)
        (mem_Icc.mpr ⟨Nat.two_pow_pos _,Nat.log2_self_le (by omega)⟩)

theorem all_ones_iff (m : ℕ) :
    m+1 = 2^(m+1).trailingZeros ↔ ∃ d : ℕ, 2*m+1+1 = 2^d := by
  constructor
  · intro h
    exact ⟨(m+1).trailingZeros+1,by rw [Nat.pow_succ];omega⟩
  · rintro ⟨d,e⟩
    cases d with
    | zero => rw [Nat.pow_zero] at e;omega
    | succ d =>
      rw [Nat.pow_succ] at e
      rw [show m+1=2^d by omega,trailing_power]

theorem stop_eq (m : ℕ) :
    stop m = Nat.lcmUpto (2*m+1) * (if m+1=2^(m+1).trailingZeros then 4 else 1) := by
  rw [stop,cap_cases,lcm_split,Nat.pow_add,Nat.mul_assoc]
  split <;> simp

theorem four_lcm (n m : ℕ) (pos : 0 < m) (hit : Extra n (2*m+1)) :
    n+1 ∣ Nat.lcmUpto (2*m+1) * 4 := by
  apply dvd_trans (tighter_divisor _ _ pos hit)
  rw [stop_eq]
  split <;> simp

theorem optimal_at (m c : ℕ) (pos : 0 < m) :
    (∀ n, Extra n (2*m+1) → n+1 ∣ Nat.lcmUpto (2*m+1) * c) ↔
      ((∃ d : ℕ, 2*m+1+1 = 2^d) → 4 ∣ c) := by
  rw [← all_ones_iff]
  constructor
  · intro h he
    let t := (m+1).trailingZeros
    have dv := h _ (halfway (2*m+1))
    have log : (2*m+1).log2=t := by
      change m+1=2^t at he
      rw [Nat.log2_eq_iff (by omega : 2*m+1 ≠ 0),Nat.pow_succ]
      omega
    have e : 2*(2*m+1)+1+1 = 4*2^t := by unfold t;omega
    rw [e,lcm_split,log,Nat.mul_comm (Odd.common m),Nat.mul_comm 4,Nat.mul_assoc] at dv
    exact ((coprime_common m).pow_left 2).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) dv)
  · intro suffice n h
    apply dvd_trans (tighter_divisor _ _ pos h)
    rw [stop_eq]
    apply Nat.mul_dvd_mul_left
    split
    · exact suffice (by assumption)
    · exact one_dvd _

theorem optimal_uniform (c : ℕ) :
    (∀ m n, 0 < m → Extra n (2*m+1) → n+1 ∣ Nat.lcmUpto (2*m+1) * c) ↔ 4 ∣ c := by
  constructor
  · intro h
    exact (optimal_at 1 c (by decide)).mp (fun n => h 1 n (by decide)) ⟨2,rfl⟩
  · intro h m n pos
    exact (optimal_at m c pos).mpr (fun _ => h) n

end Window.Block
