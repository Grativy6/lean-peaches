import ExactBalls
noncomputable section
namespace Window.Derivative
open Finset Window.K Window.Warning Window.Warning.Lift Window.Roots Window.Missing

-- At residue zero the leading response is the count on the empty row.
theorem first_branch {k : ℕ} (hk : 0<k) :
    response (2^k.log2) 0 k % 2=1 := by
  rw [response,ite_eq_left (Nat.log2_self_le hk.ne')]
  cases k-2^k.log2 <;> rfl

theorem cap (k : ℕ) : k < 2*2^k.log2 := by
  have u := Nat.lt_log2_self (n:=k)
  rwa [pow_succ'] at u

theorem one_pass {k : ℕ} (hk : 0<k) (d : ℕ) : ∃ n, 2^d∣ways n k := by
  have y := reaches _ _ _ d 0 (cap k) (first_branch hk)
  rw [Nat.zero_mod] at y
  exact ⟨_,Nat.dvd_of_mod_eq_zero y⟩

theorem inhabited {k : ℕ} (hk : 0<k) : (places k).Nonempty := by
  let q := orderCap k
  let d := q+(q+1)
  have deep : Deep k q d := Nat.le_add_left _ _
  obtain ⟨_,ok⟩ := one_pass hk d
  obtain ⟨z,h,_⟩ := finds (default_safe hk) deep ok
  exact ⟨z,h⟩

theorem count_pos {k : ℕ} (hk : 0<k) (d L N : ℕ) :
    0<(support k L d N).card := by
  obtain ⟨_,ok⟩ := one_pass hk d
  exact card_pos.mpr ⟨_,arbitrarily_late (cap k) ok _ N⟩

end Window.Derivative
