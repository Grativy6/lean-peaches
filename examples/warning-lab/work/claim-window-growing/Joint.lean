import CompleteRate
namespace Window.Growing
open Window.K Window.Meters

variable {k m b u v t : ℕ}

theorem mod_coprime (pos : Odd m) (clean : m.Coprime k.factorial)
    {x y : ℕ} (e : x ≡ y [MOD m]) : ways x k ≡ ways y k [MOD m] := by
  apply odd_repeat pos
  rwa [cycle,ite_eq_left clean.gcd_eq_one]

theorem joint (a : Odd u) (c : Odd v) (p : Nat.Coprime u v)
    (clear : Nat.Coprime (u*v) k.factorial) :
    Attainable k (u*v) b ↔ Attainable k u b ∧ Attainable k v b := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨i,j⟩ := (Nat.modEq_and_modEq_iff_modEq_mul p).mpr h
    exact ⟨⟨n,i⟩,n,j⟩
  · rintro ⟨⟨x,h⟩,⟨y,f⟩⟩
    obtain ⟨n,s,w⟩ := Nat.chineseRemainder p x y
    refine ⟨n,(Nat.modEq_and_modEq_iff_modEq_mul p).mp ?_⟩
    exact ⟨(mod_coprime a (clear.of_dvd_left (dvd_mul_right _ _)) s).trans h,
      (mod_coprime c (clear.of_dvd_left (dvd_mul_left _ _)) w).trans f⟩

theorem same_cycle (top : 2^t ≡ 1 [MOD m]) (e : u ≡ v [MOD t]) :
    2^u ≡ 2^v [MOD m] := by
  have turn (w : ℕ) : 2^w ≡ 2^(w%t) [MOD m] := by
    have eq := (top.pow (w/t)).mul_left (2^(w%t))
    rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at eq
  have h := turn u
  rw [show u%t=v%t from e] at h
  exact h.trans (turn v).symm

theorem valid_rate (hk : 0<k) (hm : Odd m) (pos : 0<t)
    {a h : ℕ} (den : 0<h) :
    Always k m t a h ↔ a*k≤h ∧ ∀ b, t∣b → Attainable k m b := by
  rw [classification hk hm pos den,one_period hm]

def three := (2^17-1)*(2^19-1)*(2^13-1)
def four := three*29

theorem three_odd : Odd three := by decide +kernel
theorem four_odd : Odd four := by decide +kernel

theorem three_free (ub : k≤64) : three.Coprime k.factorial :=
  Nat.Coprime.of_dvd_right (Nat.factorial_dvd_factorial ub)
    (by decide +kernel : three.Coprime (64:ℕ).factorial)

theorem three_ways (low : 18≤k) (ub : k≤64) (b : ℕ) :
    Attainable k three b := by
  have good := three_free ub
  have first : Nat.Coprime ((2^17-1)*(2^19-1)) k.factorial :=
    good.of_dvd_left (dvd_mul_right _ _)
  unfold three
  rw [joint (by decide) (by decide) (by decide) good,
    joint (by decide) (by decide) (by decide) first]
  exact ⟨⟨complete_residues (a:=17) (by decide) (by decide) (by omega) _,
    complete_residues (a:=19) (by decide) (by decide) (by omega) _⟩,
    complete_residues (a:=13) (by decide) (by decide) (by omega) _⟩

theorem three_rate (low : 18≤k) (ub : k≤64) {a h : ℕ} (den : 0<h) :
    Always k three 1 a h ↔ a*k≤h := by
  rw [valid_rate (by omega : 0<k) three_odd (by decide) den]
  exact and_iff_left (fun b _ => three_ways low ub b)

end Window.Growing
