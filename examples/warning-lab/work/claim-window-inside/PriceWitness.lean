import TwoAnchors
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def charge (n k : ℕ) := (n+1)/Nat.gcd (n+1) (ways n k - base k)

theorem charge_spec (n k : ℕ) : Price n k (charge n k) := by
  let N := n+1
  let F := count (n+1) k
  let g := Nat.gcd N F
  have pg : 0<g := Nat.gcd_pos_of_pos_left F (Nat.succ_pos _)
  have a : g*(N/g)=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have b : g*(F/g)=F := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop := Nat.coprime_div_gcd_div_gcd pg
  intro c
  rw [charge,paired,Nat.add_sub_cancel_left]
  change N ∣ c*F ↔ N/g ∣ c
  rw [←show g*(N/g) ∣ g*(c*(F/g)) ↔ N ∣ c*F by rw [a,mul_left_comm g c,b],
    Nat.mul_dvd_mul_iff_left pg]
  exact ⟨cop.dvd_of_dvd_mul_right,fun z => z.trans (dvd_mul_right _ _)⟩

theorem price_eq : Price n k d ↔ charge n k=d := by
  have eq := charge_spec n k
  constructor
  · intro w
    exact Nat.dvd_antisymm ((eq _).mp ((w d).mpr (dvd_refl _)))
      ((w _).mp ((eq _).mpr (dvd_refl _)))
  rintro rfl;exact eq

theorem range_iff (k d start : ℕ) :
    (∃ n, start≤n ∧ n<start+window k ∧ charge n k=d) ↔ d∣fee k := by
  simp only [←price_eq,all_prices]

theorem fee16_first : charge 3359 16=1680 ∧ ∀ n<3359, charge n 16≠1680 := by
  have A : charge 3359 16=1680 := by
    rw [charge,←show (along 3359 16).2=ways 3359 16 by rw [along_exact]]
    decide +kernel
  have B : charge 1679 16=336 := by
    rw [charge,←show (along 1679 16).2=ways 1679 16 by rw [along_exact]]
    decide +kernel
  refine ⟨A,?_⟩
  intro n lt h
  have d : 1680∣n+1 := (price_eq.mpr h _).mp (dvd_mul_right _ _)
  rw [show n=1679 by omega] at h
  omega

theorem forty : (fee 16).divisors.card=40 := by
  rw [constants.2]
  decide +kernel

theorem price_example :
    (∀ c, 3360 ∣ c*(ways 3359 16 - 1) ↔ 1680∣c) ∧
    window 16=1058400 := by
  constructor
  · intro c
    rw [show (1:ℕ)=base 16 by decide,paired,Nat.add_sub_cancel_left]
    exact price_eq.mpr fee16_first.1 c
  rw [window,constants.2]
  decide +kernel

end Window.Inside
