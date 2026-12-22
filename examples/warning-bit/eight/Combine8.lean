import Patch8
noncomputable section
namespace Eight
open Polynomial

-- 315 = 9*5*7. The coefficients -1, 2, -2 give -35+126-90=1.
theorem combine (F : D → D) (A B C' : Poly)
    (h9 : Cleared 9 (fun z => F z * aeval z A))
    (h5 : Cleared 5 (fun z => F z * aeval z B))
    (h7 : Cleared 7 (fun z => F z * aeval z C')) :
    Cleared 315 (fun z => F z * aeval z A * aeval z B * aeval z C') := by
  obtain ⟨U,hU⟩ := h9
  obtain ⟨V,hV⟩ := h5
  obtain ⟨W,hW⟩ := h7
  refine ⟨-(U * B * C') + 2 * V * A * C' - 2 * W * A * B,?_⟩
  intro z hz
  have x := hU z hz
  have y := hV z hz
  have w := hW z hz
  simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,Int.cast_ofNat] at x y w ⊢
  linear_combination -35 * aeval z B * aeval z C' * x +
    126 * aeval z A * aeval z C' * y - 90 * aeval z A * aeval z B * w

theorem make_generator (n a b c : ℤ) (e : ℕ) (A B C' : Patch)
    (h : f n = 315*2^e)
    (pa : GoodPatch A 9 a) (pb : GoodPatch B 5 b) (pc : GoodPatch C' 7 c)
    (na : n ≡ a [ZMOD 9]) (nb : n ≡ b [ZMOD 5]) (nc : n ≡ c [ZMOD 7]) :
    ∃ g : Poly, Pure g ∧ ∀ z : D, f z=0 →
      315 * aeval z g = (n-z)*aeval z A.u.poly*aeval z B.u.poly*aeval z C'.u.poly := by
  have dv (m : ℤ) (hm : m ∣ 315) : m ∣ f n := by rw [h]; exact dvd_mul_of_dvd_left hm _
  obtain ⟨g,hg⟩ := combine (fun z => n-z) _ _ _ (clear_u _ _ _ _ pa na)
    (clear_u _ _ _ _ pb nb) (clear_u _ _ _ _ pc nc)
  obtain ⟨y,hy⟩ := combine (fun z => q (n:D) z) _ _ _
    (clear_v _ _ _ _ pa na (dv 9 (by decide))) (clear_v _ _ _ _ pb nb (dv 5 (by decide)))
    (clear_v _ _ _ _ pc nc (dv 7 (by decide)))
  simp only [Int.cast_ofNat] at hg hy
  refine ⟨g,pure_partner g y (e+A.d+B.d+C'.d) ?_,hg⟩
  intro z hz
  have dn := diff (n:D) z
  have hn : f (n:D) = 315*2^e := by unfold f at *; exact_mod_cast h
  rw [hz,sub_zero,hn] at dn
  have xa := partners _ _ pa.1 _ hz
  have xb := partners _ _ pb.1 _ hz
  have xc := partners _ _ pc.1 _ hz
  apply mul_left_cancel₀ (show (315:D)*315 ≠ 0 by norm_num)
  rw [mul_mul_mul_comm (315:D) 315, hg z hz,hy z hz]
  calc
    _ = ((n-z)*q (n:D) z) * (aeval z A.u.poly * aeval z A.v.poly) *
      (aeval z B.u.poly * aeval z B.v.poly) * (aeval z C'.u.poly * aeval z C'.v.poly) := by ring
    _ = _ := by rw [dn,xa,xb,xc];push_cast;simp only [pow_add];ring

end Eight
