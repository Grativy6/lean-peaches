import RegularShift

namespace Stripes.Lift

/-- Add an integer of exactly the same binary order. The first
    nonzero bit cancels because there is just one nonzero residue. -/
theorem cancel_units {x y : ℤ} {n : ℕ} (h : OrderTwo n x) (g : OrderTwo n (y-x)) :
    (2:ℤ)^(n+1) ∣ y := by
  obtain ⟨u,eq,hu⟩ := h.factors
  obtain ⟨v,ef,hv⟩ := g.factors
  have even : 2 ∣ v+u := by omega
  rw [sub_eq_iff_eq_add.mp ef,eq,← mul_add,pow_succ]
  exact mul_dvd_mul (dvd_refl _) even

namespace Setting
variable {r t q n x y b : ℕ} {s : Finset ℕ}

def width (r t n : ℕ) := t+J r+(n-r)

theorem up (low : r ≤ n) : width r t (n+1) = width r t n + 1 := by
  unfold width
  omega

theorem ordered (C : Setting r t s) (low : r ≤ n) (xy : x ≤ y)
    (same : x ≡ y [MOD 2^r]) :
    (2:ℤ)^width r t n ∣ regular r s y - regular r s x ↔ x ≡ y [MOD 2^n] := by
  rcases xy.eq_or_lt with h|h
  · subst y
    simp [Nat.ModEq]
  obtain ⟨e,ord⟩ := OrderTwo.exists_of_ne (show ((y-x:ℕ):ℤ) ≠ 0 by omega)
  have start : (2:ℤ)^r ∣ ((y-x:ℕ):ℤ) := by
    exact_mod_cast (Nat.modEq_iff_dvd' xy).mp same
  have hr := ord.le start
  have exactChange := C.change x hr ord
  rw [Nat.sub_add_cancel xy] at exactChange
  rw [Nat.modEq_iff_dvd' xy]
  constructor
  · intro dv
    have z := exactChange.le dv
    unfold width at z
    have le : n ≤ e := by omega
    exact_mod_cast (dvd_trans (pow_dvd_pow (2:ℤ) le) ord.lower)
  · intro dv
    have ne := ord.le (show (2:ℤ)^n ∣ ((y-x:ℕ):ℤ) by exact_mod_cast dv)
    exact dvd_trans (pow_dvd_pow _ (by unfold width;omega)) exactChange.lower

/-- The comparison goes both ways, at every precision. -/
theorem reflects (C : Setting r t s) (low : r ≤ n) (same : x ≡ y [MOD 2^r]) :
    (2:ℤ)^width r t n ∣ regular r s y - regular r s x ↔ x ≡ y [MOD 2^n] := by
  rcases le_total x y with le|le
  · exact C.ordered low le same
  · rw [← dvd_neg,neg_sub,C.ordered low le same.symm]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem iterate (C : Setting r t s) {target : ℤ} (start : r ≤ q)
    (small : b < 2^q) (dv : (2:ℤ)^width r t q ∣ regular r s b - target)
    (last : q ≤ n) :
    ∃ k : ℕ, k < 2^n ∧ k % 2^q = b ∧
      (2:ℤ)^width r t n ∣ regular r s k - target := by
  induction n,last using Nat.le_induction with
  | base => exact ⟨b,small,Nat.mod_eq_of_lt small,dv⟩
  | succ n le ih =>
    obtain ⟨k,bnd,rem,h⟩ := ih
    rw [up (start.trans le),pow_succ (2:ℕ)]
    by_cases more : (2:ℤ)^(width r t n + 1) ∣ regular r s k - target
    · exact ⟨k,by omega,rem,more⟩
    · have jump := C.step k (start.trans le)
      have adv : (2:ℤ)^(width r t n+1) ∣ regular r s (2^n+k) - target := by
        apply cancel_units (x:=regular r s k-target) ⟨h,more⟩
        rw [sub_sub_sub_cancel_right]
        exact jump
      refine ⟨2^n+k,by omega,?_,adv⟩
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 le),zero_add,Nat.mod_mod,rem]

/-- Once the r low bits are fixed, the next n−r output bits range over
    all possibilities exactly once as the next n−r input bits vary. -/
theorem permutation (C : Setting r t s) (small : b < J r) (low : r ≤ n)
    (target : ℤ) (dv : (2:ℤ)^(t+J r) ∣ target) :
    ∃! k : ℕ, k < 2^n ∧ k % 2^r = b ∧
       (2:ℤ)^width r t n ∣ regular r s k - target := by
  have first : (2:ℤ)^width r t r ∣ regular r s b - target := by
    simp only [width,Nat.sub_self,add_zero]
    exact dvd_sub (C.initial b small).lower dv
  obtain ⟨k,h⟩ := C.iterate le_rfl small first low
  refine ⟨k,h,?_⟩
  rintro y ⟨bound,rem,price⟩
  have same : y ≡ k [MOD 2^r] := rem.trans h.2.1.symm
  have exactRem := (C.reflects low same).mp (by
    rw [← sub_sub_sub_cancel_right _ _ target]
    exact dvd_sub h.2.2 price)
  exact exactRem.eq_of_lt_of_lt bound h.1

end Setting
end Stripes.Lift
