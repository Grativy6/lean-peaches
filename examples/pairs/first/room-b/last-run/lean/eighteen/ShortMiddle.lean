import CommonRow

/- A direct numerical obstacle for any central block, independent of
   the parity or factorization of the allowance. -/
namespace Window.Center
open Finset
set_option maxHeartbeats 1200000

theorem two_bound (n a e T : ℕ) (hn : 0 < n) (ha : a ≤ n) (ht : 0 < T)
    (dv : 2^e ∣ n.choose a * T) : 2^e ≤ n*T := by
  have cn := (Nat.choose_pos ha).ne'
  have eh := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero cn ht.ne')).mp dv
  rw [Nat.factorization_mul cn ht.ne', Finsupp.add_apply] at eh
  have c : 2^((n.choose a).factorization 2) ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) Nat.factorization_choose_le_log)
      (Nat.pow_log_le_self 2 hn.ne')
  have t : 2^(T.factorization 2) ≤ T :=
    Nat.le_of_dvd ht ((Nat.prime_two.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) eh)
    (by rw [pow_add]; exact Nat.mul_le_mul c t)

theorem obstruction (a d e : ℕ) (ha : 0 < a) (dv : 2^e ∣ middle a d) :
    2^e ≤ (2*a+d) * (4^d * (a+2*d).choose d) := by
  obtain ⟨M,T,_,ht,eq,bound⟩ := compressed a d
  have h : 2^e ∣ (2*a+d).choose a * T := by
    rw [←eq]
    exact dvd_mul_of_dvd_left dv _
  exact Nat.le_trans (two_bound _ _ _ T (by omega) (by omega) ht h)
    (Nat.mul_le_mul_left _ bound)

-- Use just the d-th term in (1 + 4)^(a+2d).
theorem central_choose (a d : ℕ) :
    ((a+2*d).choose d)^3 ≤ 2^(a+8*d) := by
  let n := a+2*d
  have le : 4^(n-d) * n.choose d ≤ 5^n := by
    have h := single_le_sum (s:=range (n+1)) (a:=d)
      (f:=fun j => (1:ℕ)^j * 4^(n-j) * n.choose j)
      (fun _ _ => Nat.zero_le _) (by rw [mem_range];unfold n;omega)
    have e := add_pow (1:ℕ) 4 n
    simp only [Nat.cast_id] at e
    rw [one_pow,one_mul,←e] at h
    exact h
  have q : (5^n)^3 ≤ (2*4^3)^n := by
    rw [←pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by decide) n
  have step := Nat.le_trans (Nat.pow_le_pow_left le 3) q
  rw [mul_pow,←pow_mul,mul_pow,←pow_mul] at step
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^((n-d)*3) by positivity)
  calc
    _ ≤ 2^n * 4^(3*n) := step
    _ = _ := by
      rw [show 3*n = (n-d)*3+3*d by unfold n;omega,pow_add (4:ℕ),
        show (4:ℕ)^(3*d) = 2^(6*d) by
          rw [show 6*d=2*(3*d) by omega,pow_mul 2 2]; rfl,
        show a+8*d=n+6*d by unfold n;omega,pow_add 2 n]
      ring

theorem growth (a : ℕ) (large : 72 ≤ a) : (3*a)^9 < 2^a := by
  induction a,large using Nat.le_induction with
  | base => decide
  | succ a large ih =>
    have e : (16:ℕ)*(3*(a+1)) ≤ 17*(3*a) := by omega
    apply Nat.lt_of_mul_lt_mul_left (a:=(16:ℕ)^9)
    calc
      _ ≤ 17^9*(3*a)^9 := by simpa only [mul_pow] using Nat.pow_le_pow_left e 9
      _ < 17^9*2^a := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (16^9*2)*2^a := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ 2 a];ring

theorem short_middle (a d : ℕ) (large : 72 ≤ a) (thin : 3*d ≤ a) :
    ¬2^(2*a) ∣ middle a d := by
  intro dv
  have lower := obstruction a d _ (by omega) dv
  have small : (2*a+d)^9 < 2^a := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_left (by omega : 2*a+d ≤ 3*a) 9) (growth a large)
  have u : (4^d * (a+2*d).choose d)^9 ≤ 2^(17*a) := by
    rw [mul_pow,←pow_mul,show (4:ℕ)^(d*9)=2^(18*d) by
      rw [show 18*d=2*(d*9) by omega,pow_mul 2 2];rfl]
    calc
      _ = 2^(18*d) * (((a+2*d).choose d)^3)^3 := by rw [←pow_mul]
      _ ≤ 2^(18*d) * (2^(a+8*d))^3 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (central_choose a d) 3)
      _ = 2^(18*d+(a+8*d)*3) := by rw [←pow_mul,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.lt_irrefl ((2^(2*a))^9)
  calc
    _ ≤ ((2*a+d)*(4^d * (a+2*d).choose d))^9 := Nat.pow_le_pow_left lower 9
    _ ≤ (2*a+d)^9 * 2^(17*a) := by rw [mul_pow];exact Nat.mul_le_mul_left _ u
    _ < 2^a * 2^(17*a) := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ = _ := by rw [←pow_add,←pow_mul,show a+17*a=2*a*9 by omega]

end Window.Center
