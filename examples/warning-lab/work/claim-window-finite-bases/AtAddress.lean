import Tether
namespace Window.Menu
open Window.K Window.Binary Window.Fold Window.Meters

/-- One entry fixes the allowance, a starting row and the observation base. -/
structure Place where
  k : ℕ
  a : ℕ
  p : ℕ
  high : k≤a
  pos : 1<p
  clean : Nat.Coprime p (factorial k)

namespace Place
variable (c : Place)

def factor : ℤ := factorial c.k
def whole (t : ℕ) : ℤ := c.factor * ways (c.a+c.p*t) c.k
def target (y : ℕ) : ℤ := c.factor * y

def atDepth (y d : ℕ) :=
  ∃ n, n ≡ c.a [MOD c.p] ∧ ways n c.k ≡ y [MOD c.p^d]

theorem scaled (d t y : ℕ) :
    c.whole t ≡ c.target y [ZMOD (c.p:ℤ)^d] ↔
    ways (c.a+c.p*t) c.k ≡ y [MOD c.p^d] := by
  have eq : c.whole t ≡ c.target y [ZMOD (c.p:ℤ)^d] ↔
      factorial c.k * ways (c.a+c.p*t) c.k ≡ factorial c.k*y [MOD c.p^d] := by
    rw [whole,target,factor,←Int.natCast_modEq_iff]
    push_cast
    rfl
  rw [eq]
  exact ⟨Nat.ModEq.cancel_left_of_coprime (c.clean.pow_left d).gcd_eq_one,fun e => e.mul_left _⟩

theorem at_index (d y : ℕ) :
    c.atDepth y d ↔ ∃ t, c.whole t ≡ c.target y [ZMOD (c.p:ℤ)^d] := by
  simp only [scaled]
  constructor
  · rintro ⟨n,addr,same⟩
    let L := c.k.factorial*c.p^d*c.p
    let z := n+L*c.a
    have hp := Nat.lt_trans Nat.one_pos c.pos
    have big : 0<L := by unfold L;positivity
    have ge : c.a≤z := (Nat.le_mul_of_pos_left _ big).trans (Nat.le_add_left _ _)
    have r : z ≡ n [MOD L] := Nat.add_mul_mod_self_left _ _ _
    have b := (r.of_dvd (dvd_mul_left c.p (c.k.factorial*c.p^d))).trans addr
    obtain ⟨t,f⟩ := (Nat.modEq_iff_dvd' ge).mp b.symm
    refine ⟨t,?_⟩
    rw [show c.a+c.p*t=z by omega]
    exact (shadow (k:=c.k) (z:=c.p^d) (r.of_dvd (dvd_mul_right _ _))).2 0 |>.trans same
  · rintro ⟨t,h⟩
    exact ⟨_,Nat.add_mul_mod_self_left _ _ _,h⟩

def Form (q : ℕ) (f : ℤ → ℤ) :=
  ∀ x : ℕ, c.whole x=c.whole 0+(c.p:ℤ)^q*f x

def normalized (q y : ℕ) := (c.target y-c.whole 0)/(c.p:ℤ)^q
def gate (q y : ℕ) := c.whole 0 ≡ c.target y [ZMOD (c.p:ℤ)^q]

theorem coarse (q y : ℕ) : c.gate q y ↔ ways c.a c.k ≡ y [MOD c.p^q] := by
  rw [gate,scaled,Nat.mul_zero,Nat.add_zero]

theorem unroll {q : ℕ} {f : ℤ → ℤ} (form : c.Form q f) (stable : Stable f) (y d : ℕ) :
    c.atDepth y (d+q) ↔ c.gate q y ∧ ∃ x : ℤ, f x ≡ c.normalized q y [ZMOD (c.p:ℤ)^d] := by
  have pos : (0:ℤ)<c.p := by exact_mod_cast Nat.lt_trans Nat.one_pos c.pos
  have unpack (t : c.gate q y) :
      c.target y=c.whole 0+(c.p:ℤ)^q*c.normalized q y := by
    rw [normalized,Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp t),add_sub_cancel]
  rw [at_index]
  constructor
  · rintro ⟨t,h⟩
    have g : c.gate q y := by
      have b := h.of_dvd (pow_dvd_pow _ (Nat.le_add_left q d))
      rw [form t] at b
      refine Int.ModEq.trans ?_ b
      rw [Int.modEq_iff_dvd,add_sub_cancel_left]
      exact dvd_mul_right _ _
    rw [form t,unpack g,pow_add,mul_comm ((c.p:ℤ)^d)] at h
    exact ⟨g,t,Int.ModEq.mul_left_cancel' (by positivity) (Int.ModEq.add_left_cancel' _ h)⟩
  · rintro ⟨g,x,h⟩
    let i := (x%(c.p:ℤ)^d).toNat
    have t : (i:ℤ) ≡ x [ZMOD (c.p:ℤ)^d] := by
      unfold i
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact Int.emod_emod _ _
    refine ⟨i,?_⟩
    rw [form i,unpack g,pow_add,mul_comm ((c.p:ℤ)^d)]
    exact ((stable t).trans h).mul_left'.add_left _

theorem responsive {q : ℕ} {f : ℤ → ℤ} {m u : ℤ}
    (form : c.Form q f) (shape : Near c.p m u f) (d y : ℕ) :
    c.atDepth y (d+q) ↔ ways c.a c.k ≡ y [MOD c.p^q] := by
  rw [c.unroll form shape.stable,c.coarse,and_iff_left]
  exact ⟨_,shape.solves _ _⟩

end Place
end Window.Menu
