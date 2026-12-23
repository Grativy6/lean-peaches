import LowWindow

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r C D W : ℕ} {β : ℤ}

open Address

theorem far_below (large : 16 ≤ bits A) (even : 2 ∣ A) (small : x < A)
    (high : High (moment A x 1) ((request A (bits A):ℕ):ℤ)) : False := by
  have low := Nat.pow_log_le_self 2 (by omega : A≠0)
  have := center_sixteen large low (below A) small (room_value small high)
  omega

theorem if_short (A : ℕ) (le : A ≤ k) (short : k%2^e < A) :
    e ≤ (k.choose A).factorization 2 + bits A := by
  let y := k%2^e
  have dv : 2^e ∣ k-y := Nat.dvd_sub_mod _
  have carry := choose_change y (k-y) _ A dv
  rw [Nat.sub_add_cancel (show y ≤ k from Nat.mod_le _ _),
    Nat.choose_eq_zero_of_lt (show y < A from short),Nat.sub_zero] at carry
  by_cases early : e ≤ bits A
  · omega
  have div : 2^(e-bits A) ∣ k.choose A := by
    apply (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (bits A))).mp
    rw [← pow_add,Nat.add_sub_of_le (by omega : bits A ≤ e)]
    exact carry
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos le).ne').mp div
  omega

/-- The central-row bound supplies the spare bits even when the
    19-bit representative falls short of the address. -/
theorem WindowData.inside (w : WindowData A b β) (le : A ≤ k) (small : k%2^19=b)
    (cost : Run.cost k A=C) (paid : High (moment A k 1) ((length C β:ℤ)-2)) :
    A ≤ k%2^(length C β-6) := by
  have big : A ≤ C := by unfold Run.cost at cost;omega
  have prices := w.prices big
  let e := length C β-6
  have past : 19 ≤ e := by unfold e;omega
  rcases w.support with easy|large
  · have h := Nat.mod_le (k%2^e) (2^19)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 past),small] at h
    exact easy.trans h
  by_contra! bad
  have short : k%2^e < A := bad
  have yes := if_short A le short
  have fixed : k%2^e=(k%2^e)%2^e := (Nat.mod_mod _ _).symm
  have change := (w.dom.precision (parity_of_mod (by omega : 1 ≤ e) fixed) (by omega : 1 ≤ e)).mpr fixed
  have hit : High (moment A (k%2^e) 1) ((e:ℤ)+1-3) := by
    have := change.add (paid.of_le (by unfold e;omega))
    rwa [sub_add_cancel] at this
  apply far_below large w.even short
  apply hit.of_le
  have := w.low
  unfold request
  unfold e at *
  unfold Run.cost at cost
  unfold bits at *
  omega

theorem WindowData.obtain_input (w : WindowData A b β) :
    ∃ k, A ≤ k ∧ k%2^19=b ∧ High (moment A k 1) ((length (Run.cost k A) β:ℤ)-2) := by
  have large := w.high
  obtain ⟨k,lt,rem,paid⟩ := w.lift (3*A+3) (by omega)
  have le : A ≤ k := by
    rcases w.support with low|high
    · exact low.trans (rem ▸ Nat.mod_le _ _)
    by_contra! bad
    exact far_below high w.even bad (paid.of_le (by unfold request;omega))
  have upper := (Nat.factorization_choose_le_log (n:=k) (k:=A) (p:=2)).trans_lt
    (Nat.log_lt_of_lt_pow (by omega) lt)
  have bound := w.prices (show A ≤ Run.cost k A by unfold Run.cost;omega)
  refine ⟨_,le,rem,paid.of_le ?_⟩
  have := w.top
  unfold Run.cost at *
  omega

end Stripes.Lifted
