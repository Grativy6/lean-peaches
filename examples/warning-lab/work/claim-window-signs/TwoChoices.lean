import TenReadings
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

variable {x y z : ℕ}

def fixedPart (s r : ℕ) := (s.gcd 16)*(r.gcd 6435)
def choices (s r : ℕ) := [fixedPart s r,7*fixedPart s r]

theorem coprime_from (o : b%2=1) (d : x∣2^b-1) {u : ℕ}
    (prime : u.Prime) (bad : ¬neutral u) : x.Coprime u :=
  (prime.coprime_iff_not_dvd.mpr fun v => bad (divisor_eight o (v.trans d))).symm

theorem rough (o : b%2=1) (d : x∣2^b-1) : x.Coprime (16*6435) := by
  have a := coprime_from o d (by decide : Nat.Prime 2) (by unfold neutral;decide)
  have c := coprime_from o d (by decide : Nat.Prime 3) (by unfold neutral;decide)
  have e := coprime_from o d (by decide : Nat.Prime 5) (by unfold neutral;decide)
  have f := coprime_from o d (by decide : Nat.Prime 11) (by unfold neutral;decide)
  have g := coprime_from o d (by decide : Nat.Prime 13) (by unfold neutral;decide)
  rw [show 16*6435=2^4*(3^2*5*11*13) by decide]
  exact (a.pow_right _).mul_right ((((c.pow_right _).mul_right e).mul_right f).mul_right g)

theorem among (u : n ≡ y [MOD 16]) (v : n ≡ r [MOD 6435])
    (o : b%2=1) (sm : c∣720720) (m : ∃ x, x∣2^b-1 ∧ c*x=n) :
    c∈choices y r := by
  obtain ⟨x,hx,rfl⟩ := m
  have g : c.gcd (16*6435)=fixedPart y r := by
    rw [← (rough o hx).gcd_mul_right_cancel c,
       (show Nat.Coprime 16 6435 by decide).gcd_mul,u.gcd_eq,v.gcd_eq]
    rfl
  have hc := Nat.pos_of_dvd_of_pos sm (by decide)
  have q : c / c.gcd (16*6435) ∣ 7 := quotient_dvd hc sm
  have eq := Nat.mul_div_cancel' (Nat.gcd_dvd_left c (16*6435))
  rw [g] at q eq
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp q with h|h
  · rw [h,mul_one] at eq
    exact List.mem_cons.mpr (Or.inl eq.symm)
  rw [h,mul_comm] at eq
  exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr eq.symm))

def diff (i j : ℕ) := i-j+(j-i)
def overlap (c d : ℕ) :=
  (diff (c+1) d).gcd (diff (along (d-1) 16).2 2)
def rest (c d : ℕ) := (overlap c d) / (overlap c d).gcd (720720^64)

theorem dist_dvd (a : i ≡ j [MOD p]) : p∣diff i j := by
  rcases le_total i j with l|l
  · rw [diff,Nat.sub_eq_zero_of_le l,zero_add]
    exact (Nat.modEq_iff_dvd' l).mp a
  rw [diff,Nat.sub_eq_zero_of_le l,add_zero]
  exact (Nat.modEq_iff_dvd' l).mp a.symm

theorem not_small (hp : p.Prime) (hi : 16<p) : p.Coprime (720720^64) := by
  have test : ∀ u : ℕ, u≤16 → 0<u → p.Coprime u :=
    fun u le pos => hp.coprime_iff_not_dvd.mpr fun v => by have := Nat.le_of_dvd pos v;omega
  rw [show 720720=16*9*5*7*11*13 by decide]
  apply Nat.Coprime.pow_right
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨⟨test _ (by decide) (by decide),test _ (by decide) (by decide)⟩,
    test _ (by decide) (by decide)⟩,test _ (by decide) (by decide)⟩,
    test _ (by decide) (by decide)⟩,test _ (by decide) (by decide)⟩

theorem shared (s : Window.Inside.Split n 16 b c d)
    (hb : Stem p b) (hi : 16<p) (eq : ways n 16=2^b) : p∣rest c d := by
  have v := small_anchor hb s.high
  have f : c+1 ≡ d [MOD p] := ((small_anchor hb s.low).symm.add_right 1).trans v
  have pos := Nat.pos_of_dvd_of_pos (dvd_trans s.right (dvd_refl _)) (fee_pos 16)
  have h : n ≡ d-1 [MOD p] := by
    have z := Nat.ModEq.sub (show 1≤n+1 by omega) pos v (Nat.ModEq.refl 1)
    simpa using z
  have out := (row_digit hb.1 h hi).symm
  rw [eq] at out
  have need : p∣overlap c d := by
    rw [overlap,along_exact]
    exact Nat.dvd_gcd (dist_dvd f) (dist_dvd (out.trans hb.starts))
  apply ((not_small hb.1 hi).of_dvd_right (Nat.gcd_dvd_right (overlap c d) _)).dvd_of_dvd_mul_left
  rwa [rest,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

end Window.Signs
