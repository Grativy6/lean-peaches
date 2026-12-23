import NineSwaps

/- What multiplier clears a whole column of binomial sums?
   The starting point of the column is arbitrary. -/
namespace Window.Warning.Odd
open Window.K

def Clears (start k c : Nat) : Prop :=
  ∀ n : Nat, start ≤ n → n+1 ∣ c * ways n k

def common : Nat → Nat
  | 0 => 1
  | m+1 => Nat.lcm (common m) (2*m+3)

theorem common_pos (m : Nat) : 0 < common m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.lcm_pos ih (by omega)

theorem common_dvd_product (m : Nat) : common m ∣ denom m := by
  induction m with
  | zero => exact Nat.dvd_refl _
  | succ m ih =>
    rw [common,denom,Nat.mul_comm (2*m+3)]
    exact Nat.dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul ih (Nat.dvd_refl _))

-- Pair consecutive binomial coefficients. Each pair can use the same
-- common multiple, even when its odd denominator shares factors with others.
theorem clear_odd (m n c : Nat) (h : common m ∣ c) :
    n+1 ∣ c * ways n (2*m+1) := by
  induction m with
  | zero =>
    change n+1 ∣ c * ways n 1
    rw [one_count]
    exact Nat.dvd_mul_left _ _
  | succ m ih =>
    have old := ih (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h)
    obtain ⟨u,hu⟩ := Nat.dvd_trans (Nat.dvd_lcm_right (common m) (2*m+3)) h
    rw [show 2*(m+1)+1 = 2*m+2+1 by omega,increment,increment n (2*m+1),Nat.add_assoc,
        Nat.mul_add]
    apply Nat.dvd_add old
    rw [hu,Nat.mul_comm (2*m+3),Nat.mul_assoc,adjacent n (2*m+2)]
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)

private theorem add_mod {a b c d q : Nat} (x : a%q=b%q) (y : c%q=d%q) :
    (a+c)%q=(b+d)%q := by rw [Nat.add_mod,x,y,← Nat.add_mod]

-- A period suffices here. No claim that it is the shortest.
theorem choose_shift (q k n t : Nat) (h : q^k ∣ t) :
    choose (n+t) k % q = choose n k % q := by
  induction k generalizing n t with
  | zero => simp [choose]
  | succ k ih =>
    obtain ⟨v, rfl⟩ := h
    let s := q^k*v
    have block (x : Nat) :
        choose (x+s) (k+1) % q = (choose x (k+1)+choose s (k+1)) % q := by
      induction x with
      | zero => simp [choose]
      | succ x hx =>
        rw [Nat.succ_add,choose,choose, Nat.add_assoc]
        exact add_mod (ih x s ⟨v,rfl⟩) hx
    have many (j : Nat) :
        choose (n+s*j) (k+1) % q = (choose n (k+1)+j*choose s (k+1)) % q := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [Nat.mul_succ, ← Nat.add_assoc,block,Nat.succ_mul,← Nat.add_assoc]
        exact add_mod hj rfl
    rw [Nat.pow_succ, Nat.mul_right_comm, many q, Nat.add_mul_mod_self_left]

theorem ways_shift (q k n t : Nat) (h : q^k ∣ t) :
    ways (n+t) k % q = ways n k % q := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih =>
    rw [increment,increment n]
    exact add_mod (ih (Nat.dvd_trans (Nat.pow_dvd_pow q (by omega)) h))
      (choose_shift q (k+1) n t h)

-- Move a disputed row to an arbitrarily late copy with the same
-- remainder modulo the original n+1. Any tail guarantee reaches back.
theorem all_from_tail (start k c : Nat) (h : Clears start k c) :
    Clears 0 k c := by
  intro n _
  let t := (n+1)^(k+1)*start
  have lo : start ≤ t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have per : (n+1)^(k+1) ∣ t := Nat.dvd_mul_right _ _
  have d : n+1 ∣ t := Nat.dvd_trans (show n+1 ∣ (n+1)^(k+1) by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) per
  have sub : n+1 ∣ n+t+1 := by
    rw [Nat.add_right_comm]
    exact Nat.dvd_add (Nat.dvd_refl _) d
  have hit := Nat.dvd_trans sub (h (n+t) (by omega))
  apply Nat.dvd_of_mod_eq_zero
  rw [←Nat.mul_mod_mod, ←ways_shift (n+1) k n t
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) per), Nat.mul_mod_mod]
  exact Nat.mod_eq_zero_of_dvd hit

private theorem necessary (m c : Nat) (h : Clears 0 (2*m+1) c) :
    common m ∣ c := by
  have each (j : Nat) (le : j ≤ m) : 2*j+1 ∣ c := by
    have dv := h (2*j) (by omega)
    rw [saturated _ _ (by omega)] at dv
    have cut : ¬ 2^(0+1) ∣ 2*j+1 := by change ¬ 2 ∣ 2*j+1; omega
    simpa using trim_twos dv cut
  clear h
  induction m with
  | zero => exact Nat.one_dvd _
  | succ m ih =>
    rw [common]
    apply Nat.lcm_dvd (ih fun j hj => each j (by omega))
    simpa [Nat.mul_add,Nat.add_assoc] using each (m+1) (Nat.le_refl _)

theorem odd_clears_iff (start m c : Nat) :
    Clears start (2*m+1) c ↔ common m ∣ c := by
  exact ⟨fun h => necessary m c (all_from_tail _ _ _ h),
         fun h n _ => clear_odd m n c h⟩

-- At one step before a simultaneous return to row zero, the partial
-- sums have alternating remainders 1,0,1,0,... at every visible index.
theorem before_return (q m n : Nat) (h : q^(2*m) ∣ n+1) :
    ways n (2*m) % q = 1 % q := by
  have eq (j : Nat) (hj : j ≤ 2*m) : ways (n+1) j % q = 1 % q := by
    have t := ways_shift q j 0 (n+1) (Nat.dvd_trans (Nat.pow_dvd_pow _ hj) h)
    simpa [ways] using t
  clear h
  induction m with
  | zero => simp [zero_limit]
  | succ m ih =>
    have a := eq (2*m+1) (by omega)
    have b := eq (2*m+2) (by omega)
    rw [ways] at a b
    have x := ih fun j hj => eq _ (by omega)
    rw [show 2*(m+1) = 2*m+2 by omega]
    have both : (ways n (2*m+2) + ways n (2*m+1)) % q =
        (ways n (2*m) + ways n (2*m+1)) % q := by
      rw [b,Nat.add_comm (ways n (2*m)),a]
    obtain ⟨u,v,hu⟩ := Nat.mod_eq_mod_iff.mp both
    exact (Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩).trans x

theorem even_clears_iff (start m c : Nat) : Clears start (2*m) c ↔ c = 0 := by
  constructor
  · intro h
    let q := c+1
    let n := q^(2*m+1)-1
    have e : n+1 = q^(2*m+1) := Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos c))
    have d : q ∣ n+1 := by rw [e,Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have p := before_return q m n (by rw [e]; exact Nat.pow_dvd_pow _ (by omega))
    have hit := Nat.dvd_trans d (all_from_tail _ _ _ h n (by omega))
    have z := Nat.mod_eq_zero_of_dvd hit
    rw [←Nat.mul_mod_mod,p,Nat.mul_mod_mod,Nat.mul_one,Nat.mod_eq_of_lt (Nat.lt_succ_self c)] at z
    exact z
  · rintro rfl n _
    simp

end Window.Warning.Odd

#print axioms Window.Warning.Odd.common_pos
#print axioms Window.Warning.Odd.common_dvd_product
#print axioms Window.Warning.Odd.clear_odd
#print axioms Window.Warning.Odd.choose_shift
#print axioms Window.Warning.Odd.ways_shift
#print axioms Window.Warning.Odd.all_from_tail
#print axioms Window.Warning.Odd.odd_clears_iff
#print axioms Window.Warning.Odd.before_return
#print axioms Window.Warning.Odd.even_clears_iff
