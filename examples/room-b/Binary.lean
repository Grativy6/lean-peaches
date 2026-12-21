import IntegerLaw

/- Read each nonleading binary digit of the initial population
   directly from two adjacent old rows of the final table. -/
namespace Binary
open Half Copies Finset
variable {D r n : ℕ}

def digit (D r : ℕ) := D / (2^r) % 2

theorem ordinary (p : 0<D) (h : r≤D.log2) : book D r r = D / 2^r := by
  cases r with
  | zero => simp [book]
  | succ j =>
    have high : 2 * 2^j ≤ D := by
      rw [mul_comm,← pow_succ]
      exact (Nat.le_log2 p.ne').mp h
    have large := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr high
    rw [Half.diagonal,give,ite_eq_right (by omega : D / 2^j ≠ 1),Nat.div_div_eq_div_mul,
      pow_succ]

theorem leading (p : 0<D) : D / (2^D.log2)=1 := by
  have g := (Nat.le_log2 p.ne').mp (le_refl D.log2)
  have above := (Nat.log2_lt p.ne').mp (Nat.lt_succ_self D.log2)
  rw [pow_succ,mul_comm] at above
  have low := (Nat.le_div_iff_mul_le (Nat.two_pow_pos D.log2)).mpr (show 1*2^D.log2≤D by simpa)
  have high : ¬ 2 ≤ D / 2^D.log2 := fun h =>
    above.not_ge ((Nat.le_div_iff_mul_le (Nat.two_pow_pos D.log2)).mp h)
  omega

theorem empty (p : 0<D) : book D (D.log2+1) D.log2 = 0 := by
  have t := Half.balance D D.log2 D.log2 le_rfl
  rw [ordinary p le_rfl,Half.diagonal,leading p] at t
  norm_num [give] at t
  omega

theorem read (p : 0<D) (small : r<D.log2) (past : r<n) :
    book D n r = book D n (r+1) + digit D r := by
  induction n, past using Nat.le_induction with
  | base =>
    have e := Half.balance D r r le_rfl
    rw [ordinary p small.le,ordinary p small] at e
    rw [ordinary p small]
    change book D (r+1) r = _
    unfold digit
    rw [pow_succ,← Nat.div_div_eq_div_mul] at e ⊢
    omega
  | succ n l ih =>
    have x := Half.balance D n r (by omega)
    have y := Half.balance D n (r+1) l
    omega

theorem partial_sum (p : 0<D) (early : r ≤ D.log2) (late : D.log2<n) :
    book D n r + ∑ i ∈ range r, digit D i = book D n 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e := read p (n:=n) (r:=r) early (by omega)
    rw [sum_range_succ]
    have := ih (by omega)
    omega

theorem quiet (p : 0<D) :
    book D (D.log2+1) 0 = ∑ i ∈ range D.log2, digit D i := by
  have h := partial_sum p le_rfl (Nat.lt_succ_self D.log2)
  rwa [empty p,zero_add,eq_comm] at h

end Binary
