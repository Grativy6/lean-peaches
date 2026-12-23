import GridSlope
noncomputable section
namespace Window.PowerGap
open Finset

variable {q a : ℕ} {v : ℕ → ℕ}

def Spaced (s : Finset ℕ) (g : ℕ → ℚ) :=
  ∀ i∈s, ∀ j∈s, i≠j → 1≤|g i - g j|

theorem steps (s : Finset ℕ) (g : ℕ → ℚ) (sp : Spaced s g)
    (pos : ∀ i∈s, 0≤g i) :
    (s.card:ℚ)*(s.card-1:ℚ) ≤ 2*∑ i∈s,g i := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨x,hx,mn⟩ := exists_min_image s g ne
    have spread : Spaced (s.erase x) (fun i => g i-1) := by
      intro i hi j hj diff
      rw [sub_sub_sub_cancel_right]
      exact sp _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj) diff
    have high (i) (hi : i ∈ s.erase x) : 0≤g i - 1 := by
      obtain ⟨dif,mem⟩ := mem_erase.mp hi
      have u := sp i mem x hx dif
      rw [abs_of_nonneg (sub_nonneg.mpr (mn i mem))] at u
      linarith [pos x hx]
    have l := ih _ (erase_ssubset hx) _ spread high
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at l
    rw [←sum_erase_add _ _ hx, ←card_erase_add_one hx]
    push_cast
    linarith [pos x hx]

theorem lattice (cop : q.Coprime a)
    (code : ∀ t, v t ≡ a*t [MOD q]) :
    Spaced (range q) (fun t => v t) := by
  intro i hi j hj ne
  have diff : v i ≠ v j := by
    intro e
    have same := (code i).symm.trans (e ▸ code j : v i ≡ a*j [MOD q])
    exact ne ((Nat.ModEq.cancel_left_of_coprime cop same).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj))
  rcases lt_or_gt_of_ne diff with lt|gt
  · have : (v i:ℚ)+1≤v j := by exact_mod_cast lt
    rw [abs_of_nonpos (by linarith : (v i:ℚ)-v j≤0)];linarith
  have : (v j:ℚ)+1≤v i := by exact_mod_cast gt
  rw [abs_of_nonneg (by linarith : 0≤(v i:ℚ)-v j)];linarith

theorem squeezed (pq : 0<q) (f : ℕ → ℚ) (z : ℚ)
    (sp : Spaced (range q) (fun i => v i))
    (bounds : ∀ i∈range q, 0≤f i ∧ f i≤1 ∧ |q*f i+v i-z|≤2) :
    |∑ i∈range q,(2*f i-1)| ≤ 9 := by
  have top : Spaced (range q) (fun i => z+2-v i) := by
    intro i hi j hj ne
    have a := sp i hi j hj ne
    rwa [sub_sub_sub_cancel_left,abs_sub_comm]
  have bottom : Spaced (range q) (fun i => (v i:ℚ)+q+2-z) := by
    intro i hi j hj ne
    rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    exact sp _ hi _ hj ne
  have pos : (0:ℚ)<q := by exact_mod_cast pq
  have upper (i) (hi : i ∈ range q) : 0≤z+2-v i := by
    obtain ⟨h,_,e⟩ := bounds i hi
    linarith [(abs_le.mp e).2,mul_nonneg pos.le h]
  have lower (i) (hi : i ∈ range q) : 0≤(v i:ℚ)+q+2-z := by
    obtain ⟨_,h,e⟩ := bounds i hi
    linarith [(abs_le.mp e).1,mul_le_mul_of_nonneg_left h pos.le]
  have A := steps _ _ top upper
  have B := steps _ _ bottom lower
  have C := abs_sum_le_sum_abs (fun i => q*f i + v i - z) (range q)
  have D := C.trans (sum_le_sum (fun i hi => (bounds i hi).2.2))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ←mul_sum] at A B D ⊢
  rw [abs_le] at D ⊢
  constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith

end Window.PowerGap
