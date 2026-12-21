import Readings

/- The target enters only in the comparison layer. CODATA 2022
   inverse central value 137.035999177, standard uncertainty 21e-9.
   Use one standard uncertainty as a comparison band. -/
namespace CompareTail

def hit (m d : Nat) :=
  0<d ∧ 35999156*d ≤ 1000000000*m ∧ 1000000000*m ≤ 35999198*d

/-- An integer total spread over fair 16-bit histories. Even observing
    all sixteen earlier labels cannot make an integer mean hit. -/
theorem full_grid (m : Nat) : ¬ hit m (2^16) := by
  unfold hit
  omega

theorem any_decision (f : List (Fin 2) → Bool) :
    ¬ hit (Pascal.tally 16 (fun w => if f w then 1 else 0)) (2^16) :=
  full_grid _

theorem point_grid (m : Nat) : ¬ hit m (Triangle.count 16) := by
  rw [(Triangle.at_137 16).mpr rfl]
  unfold hit
  omega

/-- The normalized loss convention would use 137 / (1-p), with
    p the probability of a yes. Every binary event misses here too. -/
theorem normalized (m : Nat) : ¬ hit (137*m) (65536-m) := by
  unfold hit
  omega

theorem diagonal_low : 137*17*1000000000 < 35999156*(65536-17) := by decide

theorem tight_grid (m d : Nat) (h : hit m d) :
    167*d < 4639*m ∧ 250*m < 9*d := by
  unfold hit at h
  omega

/-- Adjacent rational bounds. Their cross product differs by one.
    Every positive denominator in between is at least their sum. -/
theorem minimum (m d : Nat) (h : hit m d) : 4889 ≤ d := by
  have e := tight_grid m d h
  omega

theorem equality (m : Nat) : hit m 4889 ↔ m=176 := by
  unfold hit
  omega

theorem no_below_23 {b m : Nat} (h : hit m (2^b)) : 23 ≤ b := by
  apply Nat.le_of_not_gt
  intro l
  have e : 2^(22-b)*2^b=2^22 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨_,x,y⟩ := h
  have u := Nat.mul_le_mul_left (2^(22-b)) x
  have v := Nat.mul_le_mul_left (2^(22-b)) y
  rw [Nat.mul_left_comm _ 35999156, Nat.mul_left_comm _ 1000000000,e] at u
  rw [Nat.mul_left_comm _ 1000000000, Nat.mul_left_comm _ 35999198,e] at v
  omega

theorem grid_23 : hit 301983 (2^23) := by unfold hit;decide

/-- Equal probabilities on both complete alphabets leave no
    nontrivial choice. Even the two events can be unrelated. -/
theorem two_alphabets (x y : Nat) (l : x ≤ 65536)
    (same : 48661191875666868481*x = 65536*y) : x=0 ∨ x=65536 := by
  have factor : x + 65536*(25661917914046060815*x) = 65536*(34561*y) := by
    calc
      _ = (1 + 65536 * 25661917914046060815)*x := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      _ = 34561 * (48661191875666868481*x) := by rw [← Nat.mul_assoc 34561]
      _ = _ := by rw [same,Nat.mul_left_comm 34561]
  have bound : ∀ a b : Nat, x + 65536*a = 65536*b → x=0 ∨ x=65536 := by
    clear same factor
    intro a b e
    omega
  exact bound _ _ factor

end CompareTail
