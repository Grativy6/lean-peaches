import Windows

/-! When all four sign choices occur in a positive interval.
Use two representatives and their complements in one period. -/
namespace TwoPrimes
variable {p q D : ℕ}

def Rectangle (p q D : ℕ) : Prop :=
  ∃ a b, Admitted p q D a ∧ Admitted p q D b ∧ a < b ∧
    a+b < p*q ∧ Together p q a b ∧ p*q-a ≤ D

private theorem second_multiple {x m : ℕ} (d : m ∣ x) (pos : 0 < x) :
    x = m ∨ 2*m ≤ x := by
  obtain ⟨k,rfl⟩ := d
  by_cases low : k ≤ 1
  · interval_cases k <;> simp_all
  · right
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)

/-- The first full set of signs can occur strictly after the two-bit transition. -/
theorem four_threshold (h : Frame p q) :
    Rectangle p q D ↔ p*q + 2*p + q ≤ 2*D := by
  have hp := h.low
  have lt := h.lt
  have p4 := h.p4
  have q4 := h.q4
  have odd : (p*q)%2=1 := by
    rw [Nat.mul_mod]; simp [show p%2=1 by omega,show q%2=1 by omega]
  constructor
  · rintro ⟨a,b,_,_,ab,add,⟨first,second⟩,cap⟩
    have n : b-a > 0 := by omega
    have t : p*q-(a+b) > 0 := by omega
    unfold Match at first second
    rw [Nat.modEq_iff_dvd' ab.le] at first second
    rcases first with f|f <;> rcases second with g|g
    · have := Nat.le_of_dvd n (h.cop.mul_dvd_of_dvd_of_dvd f g)
      omega
    · have u : q ∣ p*q-(a+b) := Nat.dvd_sub (dvd_mul_left _ _) g
      rcases second_multiple f n with h1|h1 <;> rcases second_multiple u t with h2|h2 <;> omega
    · have u : p ∣ p*q-(a+b) := Nat.dvd_sub (dvd_mul_right _ _) f
      rcases second_multiple g n with h1|h1 <;> rcases second_multiple u t with h2|h2 <;> omega
    · have := Nat.le_of_dvd (by omega : 0 < a+b) (h.cop.mul_dvd_of_dvd_of_dvd f g)
      omega
  · intro cap
    have big : 2*p+q < p*q := by nlinarith
    let a := (p*q-2*p-q)/2
    let b := a+q
    have ha : 2*a + 2*p + q = p*q := by unfold a; omega
    have hb : b=a+q := rfl
    have ab : a < b := by omega
    have first : p ∣ a+b := by
      rw [show a+b=p*q-p*2 by omega]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have second : a ≡ b [MOD q] := by
      rw [Nat.modEq_iff_dvd' ab.le, show b-a=q by omega]
    have pa : ¬p ∣ a := by
      intro d
      have s : p ∣ q := by
        rw [show q=(a+b)-(a+a) by omega]
        exact Nat.dvd_sub first (dvd_add d d)
      exact (Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < p) (dvd_refl _) s) h.cop
    have qa : ¬q ∣ a := by
      intro d
      have s : q ∣ 2*p := by
        rw [show 2*p=p*q-(a+a+q) by omega]
        exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_add (dvd_add d d) (dvd_refl _))
      have u := h.cop.symm.dvd_of_dvd_mul_right s
      have := Nat.le_of_dvd (by decide : 0 < 2) u
      omega
    exact ⟨a,b,⟨by omega,by omega,pa,qa⟩,
      ⟨by omega,by omega,sum_match first pa,inherited (Or.inl second) qa⟩,
      ab,by omega,⟨Or.inr first,Or.inl second⟩,by omega⟩

end TwoPrimes
