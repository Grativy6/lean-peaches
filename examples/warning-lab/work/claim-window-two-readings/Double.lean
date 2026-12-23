import JumpSize

/- Divide odd slopes using a product that doubles the number of
   correct digits. All natural subtractions have nonnegative results. -/
namespace Window.Samples
open Window.K Window.Warning

def inv (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let u := inv d j
    let M := 2^(2^(j+1))
    u*(M+2-d*u%M) % M

theorem improve (D M u : ℕ) (pos : 0<M) (h : D*u ≡ 1 [MOD M]) :
    D*(u*(M*M+2-D*u%(M*M))%(M*M)) ≡ 1 [MOD M*M] := by
  apply Nat.ModEq.trans (Nat.ModEq.mul_left D (Nat.mod_mod _ _ : (u*(M*M+2-D*u%(M*M)))%(M*M)
    ≡ u*(M*M+2-D*u%(M*M)) [MOD M*M]))
  have lt := Nat.mod_lt (D*u) (Nat.mul_pos pos pos)
  have eq := Nat.mod_add_div (D*u) (M*M)
  have hh : (M:ℤ) ∣ (1:ℤ)-(D:ℤ)*u := by
    rw [Nat.modEq_iff_dvd] at h
    push_cast at h
    exact h
  obtain ⟨c,e⟩ := hh
  rw [Nat.modEq_iff_dvd]
  have q := congrArg (fun n : ℕ => (n:ℤ)) eq
  rw [Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show D*u%(M*M)≤M*M+2 by omega)]
  push_cast at q ⊢
  refine ⟨c*c-(D:ℤ)*u*(1+((D:ℤ)*u/(M*M))),?_⟩
  linear_combination (1-(D:ℤ)*u+M*c)*e + (D:ℤ)*u*q

theorem inv_correct (D j : ℕ) (odd : D%2=1) : D*inv D j ≡ 1 [MOD 2^(2^j)] := by
  induction j with
  | zero => rw [inv,Nat.mul_one]; exact odd
  | succ j ih =>
    rw [inv,Nat.pow_succ 2 j,Nat.mul_two,Nat.pow_add]
    exact improve _ _ _ (Nat.two_pow_pos _) ih

-- The intercept and slope have both been divided by 2^a.
def zeroDigit (A D j : ℕ) :=
  let M := 2^(2^j)
  (M-A * inv D j % M)%M

theorem zeroDigit_lt (A D j : ℕ) : zeroDigit A D j < 2^(2^j) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem zeroDigit_ok (A D j : ℕ) (odd : D%2=1) :
    2^(2^j) ∣ A + D*zeroDigit A D j := by
  let M := 2^(2^j)
  let x := A * inv D j
  let w := M-x%M
  have e : x+w ≡ 0 [MOD M] := by
    have small := Nat.mod_lt x (show 0<M from Nat.two_pow_pos _)
    have z : x%M+w=M := Nat.add_sub_of_le small.le
    rw [Nat.ModEq,←Nat.mod_add_mod,z,Nat.mod_self,Nat.zero_mod]
  have good := e.mul_left D
  rw [Nat.mul_add,Nat.mul_zero] at good
  have i := (inv_correct D j odd).mul_left A
  rw [Nat.mul_one,Nat.mul_left_comm] at i
  rw [←Nat.modEq_zero_iff_dvd]
  have d : D*zeroDigit A D j ≡ D*w [MOD M] :=
    Nat.ModEq.mul_left _ (Nat.mod_mod _ _)
  exact (i.symm.add d).trans good

end Window.Samples
