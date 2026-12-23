import Patch10
noncomputable section
namespace Ten
open Polynomial Finset

theorem pure_partner (g y : Poly) (d : ℕ)
    (check : ∀ z : D, f z = 0 → see z g * see z y = 2^d) : Pure g := by
  obtain ⟨r,hr,_⟩ := padic_split
  have at_root (i : I) := check _ (root_at _ hr i)
  have eq : N g * N y = (2:ℤ)^(d*10) := by
    apply Int.cast_injective (α:=D)
    rw [Int.cast_mul,prod_at _ hr,prod_at _ hr,←prod_mul_distrib]
    simp only [at_root,prod_const,card_univ,Fintype.card_fin,Int.cast_pow,Int.cast_ofNat,pow_mul]
  have dvd : (N g).natAbs ∣ (2:ℕ)^(d*10) := by
    have q := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_pow] at q
    exact ⟨_,q.symm⟩
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,by rw [← Int.natAbs_of_nonneg (norm_nonneg_int g),e];simp⟩


-- 14175 = 81*25*7 and 25*175 + 3*567 - 3*2025 = 1.
theorem combine (F : D → D) (A B C' : Poly)
    (h9 : Cleared 81 (fun z => F z * see z A))
    (h5 : Cleared 25 (fun z => F z * see z B))
    (h7 : Cleared 7 (fun z => F z * see z C')) :
    Cleared 14175 (fun z => F z * see z A * see z B * see z C') := by
  obtain ⟨U,hU⟩ := h9
  obtain ⟨V,hV⟩ := h5
  obtain ⟨W,hW⟩ := h7
  refine ⟨scale 25 (times (times U B) C') + scale 3 (times (times V A) C') +
      scale (-3) (times (times W A) B),?_⟩
  intro z hz
  have x := hU z hz
  have y := hV z hz
  have w := hW z hz
  simp only [see_add,see_scale,see_times z hz,Nat.cast_ofNat] at x y w ⊢
  push_cast
  linear_combination 4375 * see z B * see z C' * x +
    1701 * see z A * see z C' * y - 6075 * see z A * see z B * w

theorem make_generator (n a b c : ℤ) (e : ℕ) (A B C' : Patch)
    {a₁ a₂ b₁ b₂ c₁ c₂ : Poly}
    (h : f n = 14175*2^e)
    (pa : GoodPatch A 81 a a₁ a₂) (pb : GoodPatch B 25 b b₁ b₂) (pc : GoodPatch C' 7 c c₁ c₂)
    (na : n ≡ a [ZMOD 81]) (nb : n ≡ b [ZMOD 25]) (nc : n ≡ c [ZMOD 7]) :
    ∃ g : Poly, Pure g ∧ ∀ z : D, f z=0 →
      14175 * see z g = (n-z)*see z A.u*see z B.u*see z C'.u := by
  obtain ⟨g,hg⟩ := combine (fun z => n-z) _ _ _ (clear_u n pa na)
    (clear_u n pb nb) (clear_u n pc nc)
  obtain ⟨y,hy⟩ := combine (fun z => q (n:D) z) _ _ _
    (clear_v n pa na) (clear_v n pb nb) (clear_v n pc nc)
  simp only [Nat.cast_ofNat] at hg hy
  refine ⟨g,pure_partner g y (e+A.d+B.d+C'.d) ?_,hg⟩
  intro z hz
  have dn := diff (n:D) z
  have hn : f (n:D) = 14175*2^e := by unfold f at *; exact_mod_cast h
  rw [hz,sub_zero,hn] at dn
  have xa := partners _ _ pa.1 _ hz
  have xb := partners _ _ pb.1 _ hz
  have xc := partners _ _ pc.1 _ hz
  apply mul_left_cancel₀ (show (14175:D)*14175 ≠ 0 by norm_num)
  rw [mul_mul_mul_comm (14175:D) 14175, hg z hz,hy z hz]
  calc
    _ = ((n-z)*q (n:D) z) * (see z A.u * see z A.v) *
      (see z B.u * see z B.v) * (see z C'.u * see z C'.v) := by ring
    _ = _ := by rw [dn,xa,xb,xc];push_cast;simp only [pow_add];ring

end Ten
