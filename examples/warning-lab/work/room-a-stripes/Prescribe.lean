import BitLift

namespace Stripes.Lift
open Setting

/-- The first extra bit is always one. Retain all the low bits b and
    continue to the first threshold L. -/
theorem Setting.first_lift {r t b : ℕ} {s : Finset ℕ} (C : Setting r t s) (small : b < J r) :
    ∃ B : ℕ, B < 2^L r ∧ B % 2^(r+1) = J r + b ∧
      (2:ℤ)^width r t (L r) ∣ regular r s B := by
  have first : (2:ℤ)^width r t (r+1) ∣ regular r s (J r+b) - 0 := by
    rw [sub_zero,up le_rfl]
    have ord : OrderTwo (width r t r) (regular r s b) := by
      simpa [width] using C.initial b small
    exact cancel_units ord (C.step b le_rfl)
  have lt : J r+b < 2^(r+1) := by rw [pow_succ];unfold J at *;omega
  simpa using C.iterate (Nat.le_succ r) lt first (r_lt_L r)

theorem Setting.permanent {r t n k x : ℕ} {s : Finset ℕ} (C : Setting r t s)
    (low : r ≤ n) (value : OrderTwo (width r t n) (regular r s k))
    (rem : x % 2^(n+1) = k) : OrderTwo (width r t n) (regular r s x) := by
  have eq : k ≡ x [MOD 2^(n+1)] := by
    change k % 2^(n+1) = _
    rw [← rem,Nat.mod_mod]
  have hi := low.trans (Nat.le_succ n)
  have dv := (C.reflects hi (eq.of_dvd (pow_dvd_pow _ hi))).mpr eq
  rw [up low] at dv
  simpa using value.add dv

/-- If B has exact order at the bit u, the intervening bits can be
    taken zero. Bit u must then be one. Above u any desired first
    nonzero bit N can be prescribed on a full congruence class. -/
theorem Setting.prescribe {r t B u N : ℕ} {s : Finset ℕ} (C : Setting r t s)
    (bound : B < 2^L r) (low : L r ≤ u)
    (value : OrderTwo (width r t u) (regular r s B)) (room : u < N) :
    ∃ K : ℕ, K < 2^(N+1) ∧ K % 2^(u+1) = 2^u+B ∧
      ∀ k : ℕ, k % 2^(N+1) = K → OrderTwo (width r t N) (regular r s k) := by
  have ru := (r_lt_L r).le.trans low
  have rN := ru.trans room.le
  have less : B < 2^u := bound.trans_le (Nat.pow_le_pow_right (by decide) low)
  have hi : 2^u+B < 2^(u+1) := by rw [pow_succ]; omega
  have upB : (2:ℤ)^width r t (u+1) ∣ regular r s (2^u+B) - (2:ℤ)^width r t N := by
    apply dvd_sub
    · rw [up ru]
      exact cancel_units value (C.step B ru)
    · exact pow_dvd_pow _ (by unfold width;omega)
  obtain ⟨K,small,rem,chosen⟩ :=
    C.iterate (ru.trans (Nat.le_succ _)) hi upB (room.trans_le (Nat.le_succ _))
  rw [up rN] at chosen
  have hit : OrderTwo (width r t N) (regular r s K) := by
    simpa using (OrderTwo.pow _).add chosen
  exact ⟨K,small,rem,fun _ => C.permanent rN hit⟩

end Stripes.Lift
