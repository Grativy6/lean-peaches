import Tables12
noncomputable section
namespace Twelve
set_option exponentiation.threshold 8192
open Polynomial

private theorem pick (n : ℤ) (m : ℕ) (pos : 0 < m) :
    ∃ a : Fin m, n ≡ (a.val:ℤ) [ZMOD (m:ℤ)] := by
  have h : (0:ℤ) < m := by exact_mod_cast pos
  have lo := Int.emod_nonneg n h.ne'
  have hi := Int.emod_lt_of_pos n h
  refine ⟨⟨(n%m).toNat,by omega⟩,?_⟩
  change n % (m:ℤ) = ((n%m).toNat:ℤ) % m
  rw [Int.toNat_of_nonneg lo,Int.emod_emod]

-- The eighteenth column is supplied by the hypothetical large solution.
theorem high_impossible (n : ℤ) (e : ℕ) (he : 425 ≤ e) (h : f n = 467775 * 2^e) : False := by
  have big : (2:ℤ)^(416+9) ∣ f n := by rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _
  obtain ⟨i,hi⟩ := matches_seed n 416 (by decide) le_rfl big
  obtain ⟨a,ha⟩ := pick n 243 (by decide)
  obtain ⟨b,hb⟩ := pick n 25 (by decide)
  obtain ⟨c,hc⟩ := pick n 7 (by decide)
  obtain ⟨d,hd⟩ := pick n 11 (by decide)
  obtain ⟨g,pg,eg⟩ := make_generator n _ _ _ _ e _ _ _ _ h (corr9 a) (corr5 b) (corr7 c) (corr11 d) ha hb hc hd
  let G : J → Poly := fun j =>
    if w : j.val < 17 then (fixed ⟨j.val,w⟩).u else g
  have hg (j : J) : Pure (G j) := by
    unfold G
    split
    · exact pure_fixed _
    · exact pg
  obtain ⟨r,hr,rep⟩ := padic_split
  let x := lastLine i (sub3 a) (sub5 b) c d
  apply impossible G hg r hr (elsewhere i) (vals i x) (exps i x) (back i)
      (reduced i x (last_entry i (sub3 a) (sub5 b) c d))
  intro k j
  let z := r (elsewhere i k)
  have hz := root_at _ hr (elsewhere i k)
  have pin := rep (elsewhere i k)
  change Sees (see z (G j)) (line i x j k).v (line i x j k).e
  unfold G line
  split
  · rename_i w
    let p : K := ⟨j.val,w⟩
    exact local_cert _ _ _ (ev_residue (fixed p).u _ _ pin) (fixed_good p _)
  · obtain ⟨y,hy,ey⟩ := divide_467775 n i k z hi pin
    have doty := local_cert y _ _ ey (base_good i k)
    have co (p : Fin 32) := local_cert _ _ _ (ev_residue (corr p).u _ _ pin)
      (corr_good p (elsewhere i k))
    have gx : see z g = y*see z (corr (a9 (sub3 a))).u*see z (corr (a5 (sub5 b))).u*
        see z (corr (a7 c)).u*see z (corr (a11 d)).u := by
      apply mul_left_cancel₀ (show (467775:D) ≠ 0 by norm_num)
      rw [eg z hz,←hy]
      ring
    rw [gx]
    exact sees_mul (sees_mul (sees_mul (sees_mul doty (co (a9 (sub3 a)))) (co (a5 (sub5 b)))) (co (a7 c))) (co (a11 d))

#print axioms high_impossible
end Twelve
