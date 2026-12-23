import Rounding
namespace Window.Amp

def sizeUnit (k n : ℕ) := ratio k n * (n-k) * gap k n

theorem scaled {k n : ℕ} (far : k<n) (m : ℕ) :
    m*spacing k n 0*gap k n*L k = m*sizeUnit k n*top k n := by
  rw [show m*spacing k n 0*gap k n*L k = m*(L k*spacing k n 0)*gap k n by ring,
    exact_ratio far,sizeUnit,mass,top_eq]
  ring

theorem exact_price {k n : ℕ} (hk : 0<k) (far : 3*k<n) (m : ℕ) :
    Enough k n 0 m ↔ k*L k ≤ m*sizeUnit k n := by
  have g : 0<gap k n := by unfold gap;omega
  have t := no_rounding hk far
  have p : 0<top k n := by omega
  have w := scaled (k:=k) (n:=n) (by omega) m
  rw [capacity hk (by omega),width,Nat.div_le_iff_le_mul g]
  constructor
  · intro h
    by_contra! small
    have a := Nat.mul_le_mul_right (top k n)
      (show m*sizeUnit k n+1≤k*L k from small)
    have b := Nat.mul_le_mul_right (L k)
      (show k*top k n ≤ m*spacing k n 0*gap k n+gap k n by omega)
    rw [Nat.add_mul,one_mul] at a
    rw [Nat.add_mul,w] at b
    rw [show k*L k*top k n=k*top k n*L k by ring] at a
    omega
  · intro h
    have a := Nat.mul_le_mul_right (top k n) h
    rw [←w,show k*L k*top k n=k*top k n*L k by ring] at a
    have b := Nat.le_of_mul_le_mul_right a (Nat.lcmUpto_pos k)
    omega

theorem fixed_price {k n : ℕ} (hk : 0<k) (far : 3*k<n) :
    Fixed k n 0 ↔ k*L k ≤ sizeUnit k n := by
  rw [fixed_iff hk (by omega),exact_price hk far,one_mul]

theorem pattern_quotient {k n : ℕ} (far : k<n) :
    imprint k n * ratio k n = k.factorial * L k := by
  have t : 0<mass n k := Nat.mul_pos (by omega : 0<n-k) (Nat.choose_pos far.le)
  apply Nat.eq_of_mul_eq_mul_right t
  calc
    _ = imprint k n*(mass n k*ratio k n) := by ring
    _ = _ := by rw [←exact_ratio far,mul_left_comm,formed far];ring

theorem ratio_pos {k n : ℕ} (far : k<n) : 0<ratio k n := by
  have h : 0<k.factorial*L k := Nat.mul_pos (Nat.factorial_pos k) (Nat.lcmUpto_pos k)
  rw [←pattern_quotient far] at h
  exact Nat.pos_of_mul_pos_left h

-- The minimum number of labels is the ceiling of a quotient involving
-- only the row, the allowance and k+1 gcds of small remainders.
theorem arithmetic_price {k n : ℕ} (hk : 0<k) (far : 3*k<n) (m : ℕ) :
    Enough k n 0 m ↔ k*imprint k n ≤ m*((n-k)*gap k n*k.factorial) := by
  rw [exact_price hk far]
  have lp : 0<L k := Nat.lcmUpto_pos k
  have ip : 0 < imprint k n :=
    Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_right _ lp
  rw [←Nat.mul_le_mul_left_iff ip]
  rw [show imprint k n*(m*sizeUnit k n) =
    m*((n-k)*gap k n)*(imprint k n*ratio k n) by unfold sizeUnit;ring,
    pattern_quotient (by omega : k<n)]
  rw [show m*((n-k)*gap k n)*(k.factorial*L k)=
    m*((n-k)*gap k n*k.factorial)*L k by ring,←mul_assoc,mul_comm (imprint k n) k,
    Nat.mul_le_mul_right_iff lp]

end Window.Amp
