import Rim
namespace Window.PrimeBand

open Window.K Window.Warning Window.Growing

-- The exponent is i places below the top of a Fermat period.
-- Both powers carry a common 2^min(i,j), removed before testing.
def entry (s i j : ℕ) : ℤ :=
  (2:ℤ)^(i-min i j) - (2:ℤ)^(j-min i j) +
    (-1:ℤ)^(s-j)*(2:ℤ)^(max i j)*stair s j

variable {s i j p k b : ℕ}

theorem scaled (s i j : ℕ) :
    2^i*turn s j-(2:ℤ)^j = 2^(min i j)*entry s i j := by
  have a : (2:ℤ)^min i j*2^(i-min i j)=2^i := by rw [←pow_add];congr 1;omega
  have c : (2:ℤ)^min i j*2^(j-min i j)=2^j := by rw [←pow_add];congr 1;omega
  have t : (2:ℤ)^min i j*2^(max i j)=2^i*2^j := by rw [←pow_add,←pow_add];congr 1;omega
  unfold entry turn
  linear_combination -a + c - (-1:ℤ)^(s-j)*stair s j*t

theorem discount (odd : Odd p) (a : ℕ) (z : ℤ) :
    (p:ℤ) ∣ 2^a*z ↔ p∣z.natAbs := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl]
  exact ⟨((Nat.coprime_two_left.mpr odd).symm.pow_right a).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

theorem tail_residue (prime : Nat.Prime p) (odd : Odd p)
    (fit : k+s+1=p) (inside : j≤s) (align : 2^(b+i) ≡ 1 [MOD p]) :
    (ways (p-1-j) k ≡ 2^b [MOD p]) ↔ p∣(entry s i j).natAbs := by
  let y := ways (p-1-j) k
  have left : 2^(i+j)*y ≡ 2^i*turn s j [ZMOD (p:ℤ)] := by
    rw [pow_add,mul_assoc]
    exact (band prime odd fit inside).mul_left _
  have right : 2^(i+j)*(2:ℤ)^b ≡ 2^j [ZMOD (p:ℤ)] := by
    have a : (2:ℤ)^(b+i) ≡ 1 [ZMOD (p:ℤ)] := by exact_mod_cast align
    rw [←pow_add,show i+j+b=j+(b+i) by omega,pow_add]
    simpa using a.mul_left (2^j)
  have split : y ≡ 2^b [MOD p] ↔ (2:ℤ)^(i+j)*y ≡ 2^(i+j)*(2:ℤ)^b [ZMOD (p:ℤ)] := by
    rw [show (2:ℤ)^(i+j)*y=((2^(i+j)*y:ℕ):ℤ) by push_cast;rfl,
      show (2:ℤ)^(i+j)*(2:ℤ)^b=((2^(i+j)*2^b:ℕ):ℤ) by push_cast;rfl,Int.natCast_modEq_iff]
    exact ⟨fun e => e.mul_left _,Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_left.mpr odd).symm.pow_right _).gcd_eq_one⟩
  rw [←discount odd (min i j),←scaled,←Int.modEq_iff_dvd]
  exact split.trans ⟨fun e => right.symm.trans (e.symm.trans left),
    fun e => left.trans (e.symm.trans right.symm)⟩

theorem test (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (align : 2^(b+i) ≡ 1 [MOD p]) :
    Attainable k p b ↔
      (∃ r≤k, 2^r ≡ 2^b [MOD p]) ∨ ∃ j < s, p∣(entry s i j).natAbs := by
  rw [finite_test odd,cycle,ite_eq_left (factorial_free prime (by omega : k < p)).gcd_eq_one]
  constructor
  · rintro ⟨r,lo,h⟩
    rcases le_or_gt r k with small|big
    · exact Or.inl ⟨r,small,by rwa [saturated _ _ small] at h⟩
    · right
      refine ⟨p-1-r,by omega,(tail_residue prime odd fit (by omega) align).mp ?_⟩
      rwa [show p-1-(p-1-r)=r by omega]
  · rintro (⟨r,lt,e⟩|⟨j,lt,e⟩)
    · exact ⟨r,by omega,by rwa [saturated _ _ lt]⟩
    · exact ⟨p-1-j,by omega,(tail_residue prime odd fit lt.le align).mpr e⟩

end Window.PrimeBand
