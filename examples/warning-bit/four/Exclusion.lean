import Tables
noncomputable section
namespace Four

-- This is the unbounded exclusion. The exponent has no imposed ceiling.
theorem high_impossible (n : ℤ) (e : ℕ) (he : 29 ≤ e) (h : f n = 3 * 2^e) : False := by
  let i : I := ⟨(n%4).toNat, by omega⟩
  let j : L := ⟨(n%3).toNat, by omega⟩
  have hi : n%4 = i.val := by unfold i; simp;omega
  have hj : n%3 = j.val := by unfold j; simp;omega
  have big : 2^29 ∣ f n := by rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _
  obtain ⟨r,hr,rep⟩ := padic_split
  have hp := all_pure r hr n j hj e h
  have hn := matches_seed n big i hi
  apply impossible (polys n j) hp r hr (elsewhere i) (vtab i j) (etab i j) (back i j)
    (check_inverse i j)
  intro k z
  exact local_cert _ _ _ _ _ (congr_eval r rep n i j hn hj k z) (check_rows i j k z)

end Four
