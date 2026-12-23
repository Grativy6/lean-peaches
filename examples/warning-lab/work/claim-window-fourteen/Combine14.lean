import Patch14
noncomputable section
namespace Fourteen
open Polynomial Finset

theorem pure_partner {z₀ : D} {r : H → D} {s : D} (frame : LocalFrame r z₀ s) (g y : Poly) (d : ℕ)
    (check : ∀ z : Pair z₀, f z = 0 → see z g * see z y = 2^d) : Pure g := by
  have hr := frame.split
  have at_root (i : I) := check _ (root_at _ hr i)
  have eq : N g * N y = (2:ℤ)^(d*14) := by
    apply Int.cast_injective (α:=Pair z₀)
    rw [Int.cast_mul,prod_at _ hr,prod_at _ hr,←prod_mul_distrib]
    simp only [at_root,prod_const,card_univ,Fintype.card_fin,Int.cast_pow,Int.cast_ofNat,pow_mul]
  have dvd : (N g).natAbs ∣ (2:ℕ)^(d*14) := by
    have q := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_pow] at q
    exact ⟨_,q.symm⟩
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,by rw [← Int.natAbs_of_nonneg (norm_nonneg_int g),e];simp⟩



-- Each of the five moduli divides the same product. A Bezout identity
-- assembles their quotient in the integer coordinate system.
theorem combine {R : Type} [CommRing R] [Allows R] (F : R → R) (A B C' Y T : Poly)
    (h9 : Cleared 243 (fun z => F z * see z A))
    (h5 : Cleared 25 (fun z => F z * see z B))
    (h7 : Cleared 49 (fun z => F z * see z C'))
    (h11 : Cleared 11 (fun z => F z * see z Y))
    (h13 : Cleared 13 (fun z => F z * see z T)) :
    Cleared 42567525 (fun z => F z * see z A * see z B * see z C' * see z Y * see z T) := by
  obtain ⟨U,hU⟩ := h9
  obtain ⟨V,hV⟩ := h5
  obtain ⟨W,hW⟩ := h7
  obtain ⟨S,hS⟩ := h11
  obtain ⟨M,hM⟩ := h13
  refine ⟨scale 26 (times (times (times (times U B) C') Y) T) +
      times (times (times (times V A) C') Y) T +
      scale (-12) (times (times (times (times W A) B) Y) T) +
      scale (-4) (times (times (times (times S A) B) C') T) +
      scale 6 (times (times (times (times M A) B) C') Y),?_⟩
  intro z hz
  have x := hU z hz
  have y := hV z hz
  have w := hW z hz
  have v := hS z hz
  have l := hM z hz
  simp only [see_add,see_scale,see_times z hz,Nat.cast_ofNat] at x y w v l ⊢
  push_cast
  linear_combination 4554550 * see z B * see z C' * see z Y * see z T * x +
    1702701 * see z A * see z C' * see z Y * see z T * y -
    10424700 * see z A * see z B * see z Y * see z T * w -
    15479100 * see z A * see z B * see z C' * see z T * v +
    19646550 * see z A * see z B * see z C' * see z Y * l

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem make_generator (n a b c t l : ℤ) (e : ℕ) (A B C' Y T : Patch)
    {a₁ a₂ b₁ b₂ c₁ c₂ t₁ t₂ l₁ l₂ : Poly}
    (h : f n = 42567525*2^e)
    (pa : GoodPatch A 243 a a₁ a₂) (pb : GoodPatch B 25 b b₁ b₂)
    (pc : GoodPatch C' 49 c c₁ c₂) (pt : GoodPatch Y 11 t t₁ t₂)
    (pl : GoodPatch T 13 l l₁ l₂)
    (na : n ≡ a [ZMOD 243]) (nb : n ≡ b [ZMOD 25]) (nc : n ≡ c [ZMOD 49])
    (nt : n ≡ t [ZMOD 11]) (nl : n ≡ l [ZMOD 13]) :
    ∃ g : Poly, Pure g ∧ ∀ z : D, f z=0 →
      42567525 * see z g = (n-z)*see z A.u*see z B.u*see z C'.u*see z Y.u*see z T.u := by
  obtain ⟨r,w,s,hr,_⟩ := local_frame
  obtain ⟨g,hg⟩ := combine (fun z : Pair w => n-z) _ _ _ _ _ (clear_u n pa na)
    (clear_u n pb nb) (clear_u n pc nc) (clear_u n pt nt) (clear_u n pl nl)
  obtain ⟨y,hy⟩ := combine (fun z => q (n:Pair w) z) _ _ _ _ _
    (clear_v n pa na) (clear_v n pb nb) (clear_v n pc nc) (clear_v n pt nt) (clear_v n pl nl)
  simp only [Nat.cast_ofNat] at hg hy
  refine ⟨g,pure_partner hr g y (e+A.d+B.d+C'.d+Y.d+T.d) ?_,?_⟩
  · intro z hz
    have dn := diff (n:Pair w) z
    have hn : f (n:Pair w) = 42567525*2^e := by unfold f at *; exact_mod_cast h
    rw [hz,sub_zero,hn] at dn
    have xa := partners _ _ pa.1 _ hz
    have xb := partners _ _ pb.1 _ hz
    have xc := partners _ _ pc.1 _ hz
    have xt := partners _ _ pt.1 _ hz
    have xl := partners _ _ pl.1 _ hz
    have unit : IsUnit (42567525 : Pair w) := by
      have h0 := (odd_is_unit 42567525 (by decide)).map (inc w)
      rw [map_intCast,Int.cast_ofNat] at h0
      exact h0
    apply (unit.mul unit).mul_right_inj.mp
    rw [mul_mul_mul_comm (42567525:Pair w) 42567525, hg z hz,hy z hz]
    calc
      _ = ((n-z)*q (n:Pair w) z) * (see z A.u * see z A.v) * (see z B.u * see z B.v) *
        (see z C'.u * see z C'.v) * (see z Y.u * see z Y.v) * (see z T.u * see z T.v) := by ring
      _ = _ := by rw [dn,xa,xb,xc,xt,xl];push_cast;simp only [pow_add];ring
  · intro z hz
    have root : f (inc w z) = 0 := by
      have aux := congrArg (inc w) hz
      unfold f at *
      simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] using aux
    apply (QuadraticAlgebra.algebraMap_injective (a:=w) (b:=(0:D)))
    simp only [map_ofNat,map_sub,map_mul,map_intCast,see_map]
    exact hg _ root

end Fourteen
