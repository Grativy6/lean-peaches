import LargerRows
namespace Window.EvenRoot
open Window.K Window.Warning Window.Samples

-- A positive leading residual pays for zeros. Preserve 90 on
-- the initial list instead of assuming halfway is the only hit.
set_option exponentiation.threshold 4096
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

theorem two_setup :
    signBit 1=false ∧ size 1 64+2≤2^72 ∧ above 2 (2^72)=[90] := by decide +kernel

theorem two_clear : Cleared 1 1088 6 := by
  intro j hj
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl
  · right
    decide +kernel
  · exact Or.inl ⟨16,by decide +kernel⟩

theorem carry_ninety (n : ℕ) (lo : n<2^1024) :
    Extra n 2 ↔ n=5 ∨ n=90 := by
  have p := extend (by decide) two_clear (by decide : 1*1024+2^6≤1088)
    (B:=2^72) (by norm_cast) _ lo
  rw [show 2*1=2 by rfl,two_setup.2.2,List.mem_singleton] at p
  exact p

-- An all-zero fractional stream passes *every* local zero-run
-- test. This would defeat the simple digit filter by itself.
theorem all_zero_word (p : ℕ) : word 1 1 p=16*2^p := by
  have t : target 1 1 p = (16*2^p)^2 := by
    rw [target,mul_pow]
    rfl
  rw [word,t,sq,Nat.sqrt_eq]

theorem all_zero_patch (s d : ℕ) : patch 1 1 s d := by
  intro i l
  rw [two_setup.1,all_zero_word]
  exact last_digits false (by
    simp only [Bool.toNat_false,Nat.add_zero]
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _) l

theorem rejects_it_anyway {s n : ℕ} (h : ways n 2=2^(1+2*s)) : n<346 := by
  by_contra! late
  have p : size 1 0+2=346 := by decide +kernel
  have z := imperfect (m:=1) (by decide) h (d:=0) (ready_at (by omega))
  exact z ⟨16,by decide +kernel⟩

theorem zero_boundary :
    paint false 8 0=255 ∧ flags false 8 0 3=1 ∧ flags false 7 0 3=0 ∧
    flags true 8 0 3=0 ∧ flags false 8 255 3=0 ∧ flags true 8 255 3=1 := by
  decide +kernel

theorem colors :
    signBit 1=false ∧ signBit 6=false ∧ signBit 7=true ∧ signBit 8=true := by
  decide +kernel

end Window.EvenRoot
