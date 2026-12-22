import Tables6
noncomputable section
namespace Six

-- No upper bound on the exponent e. Each candidate meets one of six
-- 2-adic roots and one of fifteen integer residue classes.
theorem high_impossible (n : ℤ) (e : ℕ) (he : 76 ≤ e) (h : f n = 45 * 2^e) : False := by
  have big : 2^(72+4) ∣ f n := by rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _
  obtain ⟨i,hi⟩ := matches_seed n 72 (by decide) le_rfl big
  let t : T := ⟨(n%15).toNat, by omega⟩
  let u := n/15
  have decomp : (t.val:ℤ)+15*u = n := by unfold u t; simp; omega
  rw [← decomp] at h hi
  obtain ⟨r,hr,rep⟩ := padic_split
  apply impossible (polys t u) (all_pure _ _ e h) r hr (elsewhere i)
    (vtab i t) (etab i t) (back i t) (check_inverse i t)
  intro k z
  exact local_cert _ _ _ _ _ (congr_eval r rep u i t hi k z) (check_rows i t k z)

#print axioms high_impossible
end Six
