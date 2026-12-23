import Order12
noncomputable section
namespace Twelve
open Polynomial Finset
open scoped ComplexConjugate

def mass (x : Poly) := Nraw (num x).poly
def N (x : Poly) : ℤ := mass x / (135^12)

theorem mass_prod {A : Type} [CommRing A] [IsDomain A] [Allows A]
    (r : I → A) (hr : Split r) (x : Poly) :
    (mass x : A) = 135^12 * ∏ i, see (r i) x := by
  unfold mass
  rw [prod_raw r hr]
  simp only [E.at_poly,← unscale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem mass_mul (x y : Poly) :
    mass x * mass y = (135:ℤ)^12 * mass (times x y) := by
  obtain ⟨a,b,c,d,e,z,h⟩ := complex_split
  apply Int.cast_injective (α:=ℂ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mass_prod _ h,
    fun i => see_times _ (root_at _ h i) x y,prod_mul_distrib]
  ring

-- If b^(k-1) divides a^k for every k, a/b has no denominator.
private theorem clear (a b : ℕ) (pos : 0 < b)
    (h : ∀ t : ℕ, b^t ∣ a^(t+1)) : b ∣ a := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right a pos
  have au : u*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have bv : v*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have vp : 0 < v := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at bv;omega)
  have co : v.Coprime u := (Nat.coprime_div_gcd_div_gcd gp).symm
  have cut : v = 1 := by
    by_contra bad
    have t := h g
    rw [← au,← bv,mul_pow,mul_pow,pow_succ g g,←mul_assoc,mul_right_comm (u^(g+1))] at t
    have rem : v^g ∣ g := ((co.pow_left g).pow_right (g+1)).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<g^g) t)
    have ge : 2^g ≤ v^g := Nat.pow_le_pow_left (by omega) _
    have := Nat.le_of_dvd gp rem
    have := Nat.lt_two_pow_self (n:=g)
    omega
  rw [cut,one_mul] at bv
  exact ⟨u, by rw [←bv,mul_comm];exact au.symm⟩

theorem mass_clear (x : Poly) : (135:ℤ)^12 ∣ mass x := by
  have all (t : ℕ) : ∃ y, mass x^(t+1) = ((135:ℤ)^12)^t * mass y := by
    induction t with
    | zero => exact ⟨x,by ring⟩
    | succ t ih =>
      obtain ⟨y,e⟩ := ih
      refine ⟨times y x,?_⟩
      rw [pow_succ (mass x),e,mul_assoc,mass_mul,pow_succ ((135:ℤ)^12),mul_assoc]
  rw [← Int.natAbs_dvd_natAbs]
  apply clear _ _ (by decide)
  intro t
  rw [← Int.natAbs_pow,← Int.natAbs_pow,Int.natAbs_dvd_natAbs]
  obtain ⟨y,hy⟩ := all t
  exact ⟨mass y,hy⟩

theorem prod_at {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Allows A]
    (r : I → A) (hr : Split r) (x : Poly) :
    (N x:A) = ∏ i, see (r i) x := by
  have e : (135:ℤ)^12 * N x = mass x := Int.mul_ediv_cancel' (mass_clear x)
  have ea := congrArg (fun w : ℤ => (w:A)) e
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mass_prod _ hr] at ea
  exact mul_left_cancel₀ (by norm_num : (135:A)^12 ≠ 0) ea

def stepPower (x : Poly) : ℕ → Poly
  | 0 => scalar 1
  | k+1 => times (stepPower x k) x

def word (g : J → Poly) (a : V) : Poly :=
  (List.finRange 18).foldr (fun j w => times (stepPower (g j) (a j)) w) (scalar 1)

theorem word_at {A : Type} [CommRing A] [Allows A] (z : A) (hz : f z=0)
    (g : J → Poly) (a : V) :
    see z (word g a) = ∏ j, see z (g j) ^ a j := by
  have powers (u : Poly) (n : ℕ) : see z (stepPower u n) = see z u ^ n := by
    induction n with
    | zero => simp [stepPower,see_scalar]
    | succ n h => rw [stepPower,see_times z hz,h,pow_succ]
  have fold (l : List J) :
      see z (l.foldr (fun j w => times (stepPower (g j) (a j)) w) (scalar 1)) =
        (l.map (fun j => see z (g j) ^ a j)).prod := by
    induction l with
    | nil => simp [see_scalar]
    | cons j l h => simp only [List.foldr_cons,see_times z hz,powers,h,List.map_cons,List.prod_cons]
  unfold word
  rw [fold,←List.ofFn_eq_map,Fin.prod_ofFn]

end Twelve
