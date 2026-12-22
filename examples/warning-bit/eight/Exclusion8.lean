import Tables8
noncomputable section
namespace Eight
open Polynomial

-- The twelfth column is supplied by the hypothetical large solution.
theorem high_impossible (n : ℤ) (e : ℕ) (he : 108 ≤ e) (h : f n = 315 * 2^e) : False := by
  have big : (2:ℤ)^(104+4) ∣ f n := by rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _
  obtain ⟨i,hi⟩ := matches_seed n 104 (by decide) le_rfl big
  let a : Fin 9 := ⟨(n%9).toNat,by omega⟩
  let b : Fin 5 := ⟨(n%5).toNat,by omega⟩
  let c : Fin 7 := ⟨(n%7).toNat,by omega⟩
  have ha : n ≡ (a.val:ℤ) [ZMOD 9] := by unfold a Int.ModEq; simp;omega
  have hb : n ≡ (b.val:ℤ) [ZMOD 5] := by unfold b Int.ModEq; simp;omega
  have hc : n ≡ (c.val:ℤ) [ZMOD 7] := by unfold c Int.ModEq; simp;omega
  obtain ⟨g,pg,eg⟩ := make_generator n _ _ _ e _ _ _ h (corr9 a) (corr5 b) (corr7 c) ha hb hc
  let G : J → Poly := fun j =>
    if w : j.val < 11 then (fixed ⟨j.val,w⟩).u.poly else g
  have hg (j : J) : Pure (G j) := by
    unfold G
    split
    · exact pure_fixed _
    · exact pg
  obtain ⟨r,hr,rep⟩ := padic_split
  let x := lastLine i a b c
  apply impossible G hg r hr (elsewhere i) (vals i x) (exps i x) (back i)
      (reduced i x (last_entry i a b c))
  intro k j
  let z := r (elsewhere i k)
  have hz := root_at _ hr (elsewhere i k)
  have pin := rep (elsewhere i k)
  change Sees (aeval z (G j)) (line i x j k).v (line i x j k).e
  unfold G line
  split
  · rename_i w
    let p : K := ⟨j.val,w⟩
    exact local_cert _ _ _ (ev_residue (fixed p).u _ _ pin) (fixed_good p _)
  · obtain ⟨y,hy,ey⟩ := divide_315 n i k z hi pin
    have doty := local_cert y _ _ ey (base_good i k)
    have co (p : Fin 21) := local_cert _ _ _ (ev_residue (corr p).u _ _ pin)
      (corr_good p (elsewhere i k))
    have gx : aeval z g = y*aeval z (corr (a9 a)).u.poly*aeval z (corr (a5 b)).u.poly*
        aeval z (corr (a7 c)).u.poly := by
      apply mul_left_cancel₀ (show (315:D) ≠ 0 by norm_num)
      rw [eg z hz,←hy]
      ring
    rw [gx]
    exact sees_mul (sees_mul (sees_mul doty (co (a9 a))) (co (a5 b))) (co (a7 c))

#print axioms high_impossible
end Eight
