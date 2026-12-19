import ReviewerTwo

/- Continuation supplied by Chris Pang from Chat Hearthline.
   The seven further theorems from SeventeenBack, sharing the
   original five declarations with the Flight 111 experiment. -/
namespace ReviewerTwo

-- Prompter appealed. The whole seventeen is in the other output.
theorem exhibit_17 : (17 : Nat) % 0 = 17 := rfl

-- Lean's reconstruction rule works even when d = 0.
theorem reconstruct (n d : Nat) : n % d + d * (n / d) = n :=
  Nat.mod_add_div n d

-- With divisor zero this equation forces the remainder for *every*
-- proposed quotient q. The equation alone cannot pick a quotient.
theorem forced_remainder (n q r : Nat) : r + 0 * q = n ↔ r = n := by
  rw [Nat.zero_mul, Nat.add_zero]

theorem full_refund (n : Nat) : n % 0 = n :=
  (forced_remainder n (n / 0) (n % 0)).mp (reconstruct n 0)

theorem seventeen_back : (17 : Nat) / 0 * 0 + 17 % 0 = 17 := rfl

-- What if the next reader receives only the two outputs?
def slip (n d : Nat) : Nat × Nat := (n / d, n % d)

theorem same_slip : slip 17 0 = slip 17 18 := rfl

-- The exact ambiguity. A positive divisor has to exceed the numerator.
theorem all_matching_divisors (n d : Nat) :
    slip n d = (0, n) ↔ d = 0 ∨ n < d := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact Or.inl hd
    · have hrem : n % d = n := congrArg Prod.snd h
      have hlt := Nat.mod_lt n (Nat.pos_of_ne_zero hd)
      rw [hrem] at hlt
      exact Or.inr hlt
  · intro h
    cases h with
    | inl hz =>
      subst d
      unfold slip
      rw [Nat.div_zero, full_refund]
    | inr hlt =>
      unfold slip
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

end ReviewerTwo
