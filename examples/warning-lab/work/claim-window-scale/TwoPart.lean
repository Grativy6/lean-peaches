import LastOdd
namespace Window.Scale
open Window.Turn Window.EvenRoot Finset

def bits (m : ℕ) := m.factorial.factorization 2
def part (m : ℕ) := 2^(bits m)
def other (m : ℕ) := m.factorial / part m

theorem split_factorial (m : ℕ) : part m * other m=m.factorial :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

theorem part_spec (m j : ℕ) : 2^j ∣ m.factorial ↔ j ≤ bits m :=
  Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)

theorem other_odd (m : ℕ) : Odd (other m) :=
  Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero _))

theorem old_power (m : ℕ) : D m=(2:ℤ)^(2*m) := by
  rw [D,pow_mul]
  rfl

theorem drop_odd {x y : ℤ} {j : ℕ} (odd : Odd y) (h : (2:ℤ)^j ∣ x*y) :
    (2:ℤ)^j ∣ x := by
  have p : (2:ℕ)^j ∣ (x*y).natAbs := Int.natCast_dvd.mp (by push_cast;exact h)
  rw [Int.natAbs_mul] at p
  have q := ((Nat.coprime_two_left.mpr odd.natAbs).pow_left j).dvd_of_dvd_mul_right p
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_dvd.mpr q

theorem cancel_other {m : ℕ} {c : ℤ} (h : D m ∣ (m.factorial:ℤ)*c) :
    D m ∣ (part m:ℤ)*c := by
  have t : Odd (other m:ℤ) := by exact_mod_cast other_odd m
  rw [old_power] at h ⊢
  apply drop_odd t
  rw [mul_right_comm,←Nat.cast_mul,split_factorial]
  exact h

def Clears (m s : ℕ) := ∀ i≤m, D m ∣ (s:ℤ)*coeffRoot m i
def At (m s : ℕ) (x : ℤ) := D m ∣ (s:ℤ)*H m x

theorem covers {m s : ℕ} (ok : Clears m s) (x : ℤ) : At m s x := by
  unfold At H form
  rw [mul_sum]
  apply Finset.dvd_sum
  intro i it
  rw [←mul_assoc]
  exact dvd_mul_of_dvd_left (ok i (Nat.le_of_lt_succ (mem_range.mp it))) _

theorem lift {m s t : ℕ} (ok : Clears m s) (larger : s ∣ t) : Clears m t := by
  intro i le
  obtain ⟨q,rfl⟩ := larger
  rw [Nat.cast_mul,mul_right_comm]
  exact dvd_mul_of_dvd_left (ok i le) _

theorem clears_part {m : ℕ} (odd : m%2=1) : Clears m (part m) :=
  fun _ le => cancel_other (entire odd le)

theorem indispensable {m s : ℕ} {x : ℤ} (odd : m%2=1) (xo : Odd x) (h : At m s x) :
    part m ∣ s := by
  obtain ⟨u,o,a⟩ := odd_on_grid odd xo
  obtain ⟨v,b⟩ := h
  have f : (s:ℤ)*u=(m.factorial:ℤ)*v := by
    apply mul_left_cancel₀ (positive_scale m).ne'
    linear_combination -(s:ℤ)*a+(m.factorial:ℤ)*b
  have t : (2:ℤ)^bits m ∣ (s:ℤ)*u := by
    have e : (2:ℤ)^bits m ∣ (m.factorial:ℤ) := by
      exact_mod_cast (part_spec m (bits m)).mpr le_rfl
    rw [f]
    exact dvd_mul_of_dvd_left e v
  have e := drop_odd o t
  apply Int.natCast_dvd_natCast.mp
  simpa only [part,Nat.cast_pow,Nat.cast_ofNat] using e

theorem odd_case {m s : ℕ} (odd : m%2=1) : Clears m s ↔ part m ∣ s :=
  ⟨fun h => indispensable odd (by decide : Odd (1:ℤ)) (covers h 1),
    lift (clears_part odd)⟩

end Window.Scale
