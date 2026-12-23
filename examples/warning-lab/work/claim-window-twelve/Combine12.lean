import Patch12
noncomputable section
namespace Twelve
open Polynomial Finset

theorem pure_partner (g y : Poly) (d : ℕ)
    (check : ∀ z : D, f z = 0 → see z g * see z y = 2^d) : Pure g := by
  obtain ⟨r,hr,_⟩ := padic_split
  have at_root (i : I) := check _ (root_at _ hr i)
  have eq : N g * N y = (2:ℤ)^(d*12) := by
    apply Int.cast_injective (α:=D)
    rw [Int.cast_mul,prod_at _ hr,prod_at _ hr,←prod_mul_distrib]
    simp only [at_root,prod_const,card_univ,Fintype.card_fin,Int.cast_pow,Int.cast_ofNat,pow_mul]
  have dvd : (N g).natAbs ∣ (2:ℕ)^(d*12) := by
    have q := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_pow] at q
    exact ⟨_,q.symm⟩
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,by rw [← Int.natAbs_of_nonneg (norm_nonneg_int g),e];simp⟩


-- 467775 = 243*25*7*11. The four Bezout terms sum to one.
theorem combine (F : D → D) (A B C' H : Poly)
    (h9 : Cleared 243 (fun z => F z * see z A))
    (h5 : Cleared 25 (fun z => F z * see z B))
    (h7 : Cleared 7 (fun z => F z * see z C'))
    (h11 : Cleared 11 (fun z => F z * see z H)) :
    Cleared 467775 (fun z => F z * see z A * see z B * see z C' * see z H) := by
  obtain ⟨U,hU⟩ := h9
  obtain ⟨V,hV⟩ := h5
  obtain ⟨W,hW⟩ := h7
  obtain ⟨Y,hY⟩ := h11
  refine ⟨scale 179 (times (times (times U B) C') H) + scale (-9) (times (times (times V A) C') H) +
      scale (-2) (times (times (times W A) B) H) + scale (-1) (times (times (times Y A) B) C'),?_⟩
  intro z hz
  have x := hU z hz
  have y := hV z hz
  have w := hW z hz
  have v := hY z hz
  simp only [see_add,see_scale,see_times z hz,Nat.cast_ofNat] at x y w v ⊢
  push_cast
  linear_combination 344575 * see z B * see z C' * see z H * x -
    168399 * see z A * see z C' * see z H * y - 133650 * see z A * see z B * see z H * w -
    42525 * see z A * see z B * see z C' * v

theorem make_generator (n a b c t : ℤ) (e : ℕ) (A B C' H : Patch)
    {a₁ a₂ b₁ b₂ c₁ c₂ t₁ t₂ : Poly}
    (h : f n = 467775*2^e)
    (pa : GoodPatch A 243 a a₁ a₂) (pb : GoodPatch B 25 b b₁ b₂) (pc : GoodPatch C' 7 c c₁ c₂) (pt : GoodPatch H 11 t t₁ t₂)
    (na : n ≡ a [ZMOD 243]) (nb : n ≡ b [ZMOD 25]) (nc : n ≡ c [ZMOD 7]) (nt : n ≡ t [ZMOD 11]) :
    ∃ g : Poly, Pure g ∧ ∀ z : D, f z=0 →
      467775 * see z g = (n-z)*see z A.u*see z B.u*see z C'.u*see z H.u := by
  obtain ⟨g,hg⟩ := combine (fun z => n-z) _ _ _ _ (clear_u n pa na)
    (clear_u n pb nb) (clear_u n pc nc) (clear_u n pt nt)
  obtain ⟨y,hy⟩ := combine (fun z => q (n:D) z) _ _ _ _
    (clear_v n pa na) (clear_v n pb nb) (clear_v n pc nc) (clear_v n pt nt)
  simp only [Nat.cast_ofNat] at hg hy
  refine ⟨g,pure_partner g y (e+A.d+B.d+C'.d+H.d) ?_,hg⟩
  intro z hz
  have dn := diff (n:D) z
  have hn : f (n:D) = 467775*2^e := by unfold f at *; exact_mod_cast h
  rw [hz,sub_zero,hn] at dn
  have xa := partners _ _ pa.1 _ hz
  have xb := partners _ _ pb.1 _ hz
  have xc := partners _ _ pc.1 _ hz
  have xt := partners _ _ pt.1 _ hz
  apply mul_left_cancel₀ (show (467775:D)*467775 ≠ 0 by norm_num)
  rw [mul_mul_mul_comm (467775:D) 467775, hg z hz,hy z hz]
  calc
    _ = ((n-z)*q (n:D) z) * (see z A.u * see z A.v) *
      (see z B.u * see z B.v) * (see z C'.u * see z C'.v) * (see z H.u * see z H.v) := by ring
    _ = _ := by rw [dn,xa,xb,xc,xt];push_cast;simp only [pow_add];ring

end Twelve
