import SevenSwaps

/- A divisor bound for every odd allowance 2m+1 ≥ 3. The preceding
   seven-swap proof uses its own, sharper polynomial bound. -/
namespace Window.Warning.Odd
open Window.K

-- D_m = 1·3·5···(2m+1). The weights D_m/(2j+1) are encoded
-- recursively so the construction never rounds a fraction.
def denom : Nat → Nat
  | 0 => 1
  | m+1 => (2*m+3)*denom m

def weighted (c : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m+1 => (2*m+3)*weighted c m + denom m * c (2*m+2)

def total (m : Nat) := weighted (fun _ => 1) m
def rest (m n : Nat) := weighted (choose n) m
def limit (m : Nat) := denom m * 2^((2*m).log2 + (total m).trailingZeros)

theorem paired (m n : Nat) : denom m * ways n (2*m+1) = (n+1)*rest m n := by
  unfold rest
  induction m with
  | zero => simp [denom,weighted,one_count]
  | succ m ih =>
    have a := adjacent n (2*m+2)
    rw [denom,weighted, show 2*(m+1)+1 = 2*m+2+1 by omega,increment,increment n (2*m+1)]
    grind

theorem denom_pos (m : Nat) : 0 < denom m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (by omega) ih

theorem total_pos (m : Nat) : 0 < total m := by
  unfold total
  induction m with
  | zero => decide
  | succ m ih =>
    rw [weighted]
    have := Nat.mul_pos (show 0 < 2*m+3 by omega) ih
    omega

-- If the multiplier cannot supply more than l twos, the other
-- factor must supply all h that are left.
private theorem transfer (a y l h : Nat) (pos : 0 < a) (small : a < 2^(l+1))
    (div : 2^(l+h) ∣ a*y) : 2^h ∣ y := by
  obtain ⟨z,hz⟩ := div
  have cap : ¬ 2^(l+1) ∣ a := fun dvd => (Nat.not_le.mpr small) (Nat.le_of_dvd pos dvd)
  have dd : a ∣ z * 2^(l+h) := ⟨y,by rw [hz,Nat.mul_comm z]⟩
  obtain ⟨t,ht⟩ := trim_twos dd cap
  refine ⟨t,Nat.mul_left_cancel pos ?_⟩
  rw [hz,Nat.pow_add, Nat.mul_comm (2^l*2^h) z, ← Nat.mul_assoc, ht]
  grind

private theorem adjacent_mod (n k l h : Nat) (small : k+1 < 2^(l+1))
    (dvd : 2^(l+h) ∣ n+1) : (choose n k + choose n (k+1)) % 2^h = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  apply transfer (k+1) _ l h (by omega) small
  rw [adjacent]
  exact Nat.dvd_trans dvd (Nat.dvd_mul_right _ _)

private theorem step (a b c q : Nat) (ab : (a+b)%q = 0) (bc : (b+c)%q = 0) :
    a%q = c%q := by
  calc
    _ = (a+(b+c)%q)%q := by rw [bc,Nat.add_zero]
    _ = (a+b+c)%q := by rw [Nat.add_mod_mod,Nat.add_assoc]
    _ = ((a+b)%q+c)%q := (Nat.mod_add_mod _ _ _).symm
    _ = c%q := by rw [ab,Nat.zero_add]

theorem even_entries (n j l h : Nat) (small : 2*j < 2^(l+1))
    (dvd : 2^(l+h) ∣ n+1) : choose n (2*j) % 2^h = 1 % 2^h := by
  induction j with
  | zero => simp [choose]
  | succ j ih =>
    have first := adjacent_mod n (2*j) l h (by omega) dvd
    have second := adjacent_mod n (2*j+1) l h (by omega) dvd
    rw [show 2*(j+1)=2*j+1+1 by omega]
    exact (step _ _ _ _ first second).symm.trans (ih (by omega))

theorem residue (n m l h : Nat) (small : 2*m < 2^(l+1)) (dvd : 2^(l+h) ∣ n+1) :
    rest m n % 2^h = total m % 2^h := by
  unfold rest total
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := even_entries n (m+1) l h small dvd
    rw [show 2*(m+1)=2*m+2 by omega] at e
    have eq (k x y : Nat) (hx : x % 2^h = y % 2^h) : k*x % 2^h = k*y % 2^h := by
      rw [Nat.mul_mod,Nat.mul_mod k y,hx]
    simp only [weighted]
    rw [Nat.add_mod,eq _ _ _ (ih (by omega)),eq (denom m) _ _ e]
    exact (Nat.add_mod _ _ _).symm

private theorem lower (m n : Nat) (pos : 0 < m) :
    denom m * choose n 2 ≤ 3 * rest m n := by
  unfold rest
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      change 3 * choose n 2 ≤ 3 * (3*1 + 1*choose n 2)
      omega
    | succ j =>
      have a := Nat.mul_le_mul_left (2*(j+1)+3) (ih (by omega))
      rw [denom,weighted]
      rw [Nat.mul_assoc]
      refine Nat.le_trans a ?_
      rw [Nat.mul_left_comm _ 3]
      exact Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)

private theorem total_cut (m : Nat) : ¬ 2^((total m).trailingZeros+1) ∣ total m := by
  intro h
  have e := Nat.testBit_mod_two_pow (total m) ((total m).trailingZeros+1) (total m).trailingZeros
  rw [Nat.mod_eq_zero_of_dvd h, Nat.testBit_trailingZeros (by have := total_pos m; omega)] at e
  simp at e

private theorem rest_large (m n v : Nat) (pos : 0 < m) (lo : 7 ≤ n) (ge : 2^(v+1) ≤ n+1) :
    denom m * 2^v < rest m n := by
  rw [Nat.pow_succ] at ge
  have h : 2 * choose n 2 + n = n*n := by
    have a := adjacent n 0
    have b := adjacent n 1
    have base : choose n 0 = 1 := by rw [choose]
    grind
  have le : 7*n ≤ n*n := Nat.mul_le_mul_right _ lo
  have lt : 3*2^v < choose n 2 := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 3)
  rw [Nat.mul_left_comm 3]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (denom_pos m)) (lower m n pos)

-- Every odd limit from three up reduces to the divisors of a single
-- integer depending only on that limit.
theorem divisor (m n : Nat) (pos : 0 < m) (h : Extra n (2*m+1)) : n+1 ∣ limit m := by
  let l := (2*m).log2
  let v := (total m).trailingZeros
  have lo : 7 ≤ n := by have := lower_half _ _ h; omega
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp h
  have eq := paired m n
  rw [p] at eq
  have cut : ¬ 2^(l+v+1) ∣ n+1 := by
    intro high
    have dvd : 2^(l+(v+1)) ∣ n+1 := high
    have ge : 2^(v+1) ≤ n+1 :=
      Nat.le_of_dvd (by omega) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dvd)
    have rem := residue n m l (v+1) (Nat.lt_log2_self) dvd
    have cap : ¬ 2^(v+1) ∣ rest m n := by
      intro e
      apply total_cut m
      exact Nat.dvd_of_mod_eq_zero (rem.symm.trans (Nat.mod_eq_zero_of_dvd e))
    have div : rest m n ∣ denom m * 2^b := ⟨n+1,eq.trans (Nat.mul_comm _ _)⟩
    have le := Nat.le_of_dvd (Nat.mul_pos (denom_pos m) (Nat.two_pow_pos v)) (trim_twos div cap)
    exact (Nat.not_le.mpr (rest_large m n v pos lo ge)) le
  exact trim_twos (m := denom m) (b := b) ⟨rest m n,eq⟩ cut

-- This last equivalence needs no search over the exponent either.
theorem finite_test (m n : Nat) (pos : 0 < m) :
    Extra n (2*m+1) ↔
      2*(2*m+1)+1 ≤ n ∧ n < limit m ∧ n+1 ∣ limit m ∧
      ways n (2*m+1) = 2^(ways n (2*m+1)).log2 := by
  constructor
  · intro h
    have div := divisor m n pos h
    have p := Nat.mul_pos (denom_pos m)
      (Nat.two_pow_pos ((2*m).log2 + (total m).trailingZeros))
    refine ⟨lower_half _ _ h,Nat.le_of_dvd p div,div,?_⟩
    obtain ⟨_,b,eq⟩ := (power_iff _ _).mp h
    rw [eq,Nat.log2_two_pow]
  · rintro ⟨lo,_,_,test⟩
    exact (power_iff _ _).mpr ⟨by omega,_,test⟩

theorem first_limits : limit 1 = 24 ∧ limit 2 = 60 ∧ limit 3 = 6720 ∧ limit 4 = 7560 := by
  decide +kernel

#print axioms paired
#print axioms even_entries
#print axioms residue
#print axioms divisor
#print axioms finite_test
#print axioms first_limits
end Window.Warning.Odd
